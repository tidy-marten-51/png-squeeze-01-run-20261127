// png-squeeze-01-run-20261127: lossless PNG re-encoder.
//
// One program answers every instance of a set: it reads each /input/<id>/image.png
// (a stored RGBA PNG, 1280x720), decodes it, and writes the same image again as a
// PNG in as few bytes as it can. It screens colour forms (palette, grey, grey+alpha,
// RGB, RGBA, with a tRNS key when one transparent value covers every non-opaque
// pixel) and per-row filter choices (fixed 0/1/2/4, minimum-sum, fewest-pairs and
// brute-force by compressed size), then writes the winner with the smallest of
// zlib level 9 (three strategies) and its own optimal-parsing DEFLATE encoder
// (below, deflateOptimal). Everything is deterministic: no clock, no randomness,
// fixed work caps, so two executions write the same bytes.
//
// Node 22 runs `node /bot/main.ts`: built-in modules and this file only.

import { inflateSync, deflateSync, constants } from 'node:zlib';
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------------------
// PNG container: CRC-32, chunk writer, decoder (any accepted colour type).
// ---------------------------------------------------------------------------

const SIGNATURE = Uint8Array.of(137, 80, 78, 71, 13, 10, 26, 10);

const CRC_TABLE: Int32Array = (() => {
  const t = new Int32Array(256);
  for (let n = 0; n < 256; n++) {
    let c = n;
    for (let k = 0; k < 8; k++) c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
    t[n] = c;
  }
  return t;
})();

function crc32(bytes: Uint8Array, start = 0, end = bytes.length): number {
  let c = -1;
  for (let i = start; i < end; i++) c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
  return (c ^ -1) >>> 0;
}

const ascii = (s: string): Uint8Array => Uint8Array.from(s, (ch) => ch.charCodeAt(0));

function pngOf(chunks: [string, Uint8Array][]): Uint8Array {
  let size = SIGNATURE.length;
  for (const [, data] of chunks) size += 12 + data.length;
  const out = new Uint8Array(size);
  const view = new DataView(out.buffer);
  out.set(SIGNATURE, 0);
  let at = SIGNATURE.length;
  for (const [type, data] of chunks) {
    view.setUint32(at, data.length);
    out.set(ascii(type), at + 4);
    out.set(data, at + 8);
    view.setUint32(at + 8 + data.length, crc32(out, at + 4, at + 8 + data.length));
    at += 12 + data.length;
  }
  return out;
}

function ihdrOf(width: number, height: number, colourType: number): Uint8Array {
  const d = new Uint8Array(13);
  const v = new DataView(d.buffer);
  v.setUint32(0, width);
  v.setUint32(4, height);
  d[8] = 8;
  d[9] = colourType;
  return d;
}

function paeth(a: number, b: number, c: number): number {
  const p = a + b - c;
  const pa = p > a ? p - a : a - p;
  const pb = p > b ? p - b : b - p;
  const pc = p > c ? p - c : c - p;
  if (pa <= pb && pa <= pc) return a;
  return pb <= pc ? b : c;
}

const CHANNELS: Record<number, number> = { 0: 1, 2: 3, 3: 1, 4: 2, 6: 4 };

interface Decoded {
  ok: boolean;
  width: number;
  height: number;
  rgba: Uint8Array;
}

/** Decode any PNG the contest's checker accepts into RGBA, or report why not. */
function decodePng(bytes: Uint8Array): Decoded {
  const fail: Decoded = { ok: false, width: 0, height: 0, rgba: new Uint8Array(0) };
  if (bytes.length < 8 || SIGNATURE.some((b, i) => bytes[i] !== b)) return fail;
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let at = 8;
  let header: { width: number; height: number; colourType: number } | null = null;
  let palette: Uint8Array | null = null;
  let trns: Uint8Array | null = null;
  const idat: Uint8Array[] = [];
  let ended = false;
  while (at < bytes.length) {
    if (ended || at + 12 > bytes.length) return fail;
    const len = view.getUint32(at);
    if (len > 0x7fffffff || at + 12 + len > bytes.length) return fail;
    const type = String.fromCharCode(bytes[at + 4], bytes[at + 5], bytes[at + 6], bytes[at + 7]);
    if (crc32(bytes, at + 4, at + 8 + len) !== view.getUint32(at + 8 + len)) return fail;
    const data = bytes.subarray(at + 8, at + 8 + len);
    at += 12 + len;
    if (type === 'IHDR') {
      if (header !== null || len !== 13) return fail;
      const dv = new DataView(data.buffer, data.byteOffset, 13);
      header = { width: dv.getUint32(0), height: dv.getUint32(4), colourType: data[9] };
      if (data[8] !== 8 || !(header.colourType in CHANNELS) || data[10] !== 0 || data[11] !== 0 || data[12] !== 0) return fail;
    } else if (type === 'PLTE') {
      if (palette !== null || header === null || header.colourType !== 3 || idat.length > 0) return fail;
      if (len === 0 || len % 3 !== 0 || len > 768) return fail;
      palette = data;
    } else if (type === 'tRNS') {
      if (trns !== null || header === null || idat.length > 0) return fail;
      const ct = header.colourType;
      if (ct === 3) {
        if (palette === null || len > palette.length / 3) return fail;
      } else if (ct === 0 || ct === 2) {
        if (len !== (ct === 0 ? 2 : 6)) return fail;
        for (let i = 0; i < len; i += 2) if (data[i] !== 0) return fail;
      } else return fail;
      trns = data;
    } else if (type === 'IDAT') {
      if (header === null) return fail;
      if (header.colourType === 3 && palette === null) return fail;
      idat.push(data);
    } else if (type === 'IEND') {
      if (len !== 0) return fail;
      ended = true;
    } else return fail;
  }
  if (!ended || idat.length === 0 || header === null) return fail;
  const { width, height, colourType } = header;
  const bpp = CHANNELS[colourType];
  const stride = width * bpp;
  const expected = height * (stride + 1);
  let raw: Uint8Array;
  try {
    raw = new Uint8Array(inflateSync(idat.length === 1 ? idat[0] : Buffer.concat(idat), { maxOutputLength: expected + 1 }));
  } catch {
    return fail;
  }
  if (raw.length !== expected) return fail;
  const samples = new Uint8Array(height * stride);
  for (let y = 0; y < height; y++) {
    const ft = raw[y * (stride + 1)];
    if (ft > 4) return fail;
    const src = y * (stride + 1) + 1;
    const o = y * stride;
    const p = o - stride;
    if (ft === 0) samples.set(raw.subarray(src, src + stride), o);
    else if (ft === 1) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (i >= bpp ? samples[o + i - bpp] : 0);
    } else if (ft === 2) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (y > 0 ? samples[p + i] : 0);
    } else if (ft === 3) {
      for (let i = 0; i < stride; i++) samples[o + i] = raw[src + i] + (((i >= bpp ? samples[o + i - bpp] : 0) + (y > 0 ? samples[p + i] : 0)) >> 1);
    } else {
      for (let i = 0; i < stride; i++) {
        const a = i >= bpp ? samples[o + i - bpp] : 0;
        const b = y > 0 ? samples[p + i] : 0;
        const c = y > 0 && i >= bpp ? samples[p + i - bpp] : 0;
        samples[o + i] = raw[src + i] + paeth(a, b, c);
      }
    }
  }
  const n = width * height;
  const rgba = new Uint8Array(n * 4);
  if (colourType === 6) rgba.set(samples);
  else if (colourType === 2) {
    const key = trns === null ? -1 : (trns[1] << 16) | (trns[3] << 8) | trns[5];
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 3, d += 4) {
      rgba[d] = samples[s];
      rgba[d + 1] = samples[s + 1];
      rgba[d + 2] = samples[s + 2];
      rgba[d + 3] = ((samples[s] << 16) | (samples[s + 1] << 8) | samples[s + 2]) === key ? 0 : 255;
    }
  } else if (colourType === 0) {
    const key = trns === null ? -1 : trns[1];
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const g = samples[i];
      rgba[d] = rgba[d + 1] = rgba[d + 2] = g;
      rgba[d + 3] = g === key ? 0 : 255;
    }
  } else if (colourType === 4) {
    for (let i = 0, s = 0, d = 0; i < n; i++, s += 2, d += 4) {
      rgba[d] = rgba[d + 1] = rgba[d + 2] = samples[s];
      rgba[d + 3] = samples[s + 1];
    }
  } else {
    if (palette === null) return fail;
    const entries = palette.length / 3;
    const lut = new Uint8Array(entries * 4);
    for (let e = 0; e < entries; e++) {
      lut[e * 4] = palette[e * 3];
      lut[e * 4 + 1] = palette[e * 3 + 1];
      lut[e * 4 + 2] = palette[e * 3 + 2];
      lut[e * 4 + 3] = trns !== null && e < trns.length ? trns[e] : 255;
    }
    for (let i = 0, d = 0; i < n; i++, d += 4) {
      const e = samples[i];
      if (e >= entries) return fail;
      rgba[d] = lut[e * 4];
      rgba[d + 1] = lut[e * 4 + 1];
      rgba[d + 2] = lut[e * 4 + 2];
      rgba[d + 3] = lut[e * 4 + 3];
    }
  }
  return { ok: true, width, height, rgba };
}

// ---------------------------------------------------------------------------
// Analysis: what the image holds, and the colour forms it can be written in.
// ---------------------------------------------------------------------------

interface Colour {
  rgba: [number, number, number, number];
  word: number;
  count: number;
}

interface Analysis {
  opaque: boolean;
  grey: boolean;
  colours: Colour[] | null; // null when more than 256 distinct colours
}

function analyse(rgba: Uint8Array): Analysis {
  const n = rgba.length >>> 2;
  let opaque = true;
  let grey = true;
  const counts = new Map<number, number>();
  let many = false;
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const r = rgba[d];
    const g = rgba[d + 1];
    const b = rgba[d + 2];
    const a = rgba[d + 3];
    if (a !== 255) opaque = false;
    if (r !== g || r !== b) grey = false;
    if (!many) {
      const key = ((r << 24) | (g << 16) | (b << 8) | a) >>> 0;
      const k = counts.get(key);
      if (k === undefined) {
        if (counts.size === 256) many = true;
        else counts.set(key, 1);
      } else counts.set(key, k + 1);
    }
  }
  let colours: Colour[] | null = null;
  if (!many) {
    colours = [...counts.entries()].map(([word, count]) => ({
      rgba: [(word >>> 24) & 0xff, (word >>> 16) & 0xff, (word >>> 8) & 0xff, word & 0xff] as [number, number, number, number],
      word,
      count,
    }));
  }
  return { opaque, grey, colours };
}

/**
 * The one fully transparent value (grey or RGB) the image may key by tRNS
 * instead of an alpha channel: every pixel opaque or that exact value at
 * alpha 0, and no opaque pixel of the same value. Null when there is none.
 */
function transparentKey(rgba: Uint8Array, grey: boolean): number | null {
  let key = -1;
  for (let d = 0; d < rgba.length; d += 4) {
    const a = rgba[d + 3];
    if (a === 255) continue;
    if (a !== 0) return null;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (key === -1) key = v;
    else if (key !== v) return null;
  }
  if (key === -1) return null;
  for (let d = 0; d < rgba.length; d += 4) {
    if (rgba[d + 3] !== 255) continue;
    const v = grey ? rgba[d] : (rgba[d] << 16) | (rgba[d + 1] << 8) | rgba[d + 2];
    if (v === key) return null;
  }
  return key;
}

function samplesOf(rgba: Uint8Array, ct: number): Uint8Array {
  const n = rgba.length >>> 2;
  if (ct === 6) return rgba;
  const ch = ct === 0 ? 1 : ct === 4 ? 2 : 3;
  const out = new Uint8Array(n * ch);
  for (let i = 0, d = 0, s = 0; i < n; i++, d += 4, s += ch) {
    if (ct === 0) out[s] = rgba[d];
    else if (ct === 4) {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 3];
    } else {
      out[s] = rgba[d];
      out[s + 1] = rgba[d + 1];
      out[s + 2] = rgba[d + 2];
    }
  }
  return out;
}

const lumOf = (c: Colour): number => 299 * c.rgba[0] + 587 * c.rgba[1] + 114 * c.rgba[2];

/** A palette's entries: transparent ones first (by alpha), then by `order`. */
function paletteOrder(colours: Colour[], order: string): Colour[] {
  return [...colours].sort((x, y) => {
    const ta = x.rgba[3] === 255 ? 1 : 0;
    const tb = y.rgba[3] === 255 ? 1 : 0;
    if (ta !== tb) return ta - tb;
    if (ta === 0 && x.rgba[3] !== y.rgba[3]) return x.rgba[3] - y.rgba[3];
    if (order === 'luminance') return lumOf(x) - lumOf(y) || x.word - y.word;
    if (order === 'first') return 0; // first-occurrence order: keep input order
    return y.count - x.count || x.word - y.word;
  });
}

interface PaletteForm {
  plte: Uint8Array;
  trns: Uint8Array | null;
  indices: Uint8Array;
}

function paletteForm(rgba: Uint8Array, colours: Colour[], order: string): PaletteForm {
  const entries = order === 'first' ? [...colours] : paletteOrder(colours, order);
  const index = new Map<number, number>();
  entries.forEach((c, i) => index.set(c.word, i));
  const plte = new Uint8Array(entries.length * 3);
  let transparent = 0;
  entries.forEach((c, i) => {
    plte[i * 3] = c.rgba[0];
    plte[i * 3 + 1] = c.rgba[1];
    plte[i * 3 + 2] = c.rgba[2];
    if (c.rgba[3] !== 255) transparent = i + 1;
  });
  const trns = transparent === 0 ? null : Uint8Array.from(entries.slice(0, transparent), (c) => c.rgba[3]);
  const n = rgba.length >>> 2;
  const indices = new Uint8Array(n);
  for (let i = 0, d = 0; i < n; i++, d += 4) {
    const key = ((rgba[d] << 24) | (rgba[d + 1] << 16) | (rgba[d + 2] << 8) | rgba[d + 3]) >>> 0;
    indices[i] = index.get(key) as number;
  }
  return { plte, trns, indices };
}

interface Form {
  colourType: number;
  bpp: number;
  samples: Uint8Array;
  plte: Uint8Array | null;
  trns: Uint8Array | null;
  filters: (number | string)[];
}

/** Every form an image can be written in, with the filter choices each is tried with. */
function formsOf(rgba: Uint8Array): Form[] {
  const { opaque, grey, colours } = analyse(rgba);
  const forms: Form[] = [];
  if (colours !== null) {
    for (const [order, filters] of [
      ['count', [0]],
      ['luminance', [0, 'minsum', 'brute']],
      ['first', [0, 'minsum']],
    ] as [string, (number | string)[]][]) {
      const p = paletteForm(rgba, colours, order);
      forms.push({ colourType: 3, bpp: 1, samples: p.indices, plte: p.plte, trns: p.trns, filters });
    }
    if (!grey) return forms;
  }
  const key = opaque ? null : transparentKey(rgba, grey);
  let ct: number;
  let trns: Uint8Array | null = null;
  if (grey) {
    ct = opaque || key !== null ? 0 : 4;
    if (key !== null) trns = Uint8Array.of(0, key);
  } else {
    ct = opaque || key !== null ? 2 : 6;
    if (key !== null) trns = Uint8Array.of(0, key >>> 16, 0, (key >>> 8) & 0xff, 0, key & 0xff);
  }
  const bpp = { 0: 1, 2: 3, 4: 2, 6: 4 }[ct] as number;
  forms.push({
    colourType: ct,
    bpp,
    samples: samplesOf(rgba, ct),
    plte: null,
    trns,
    filters: [0, 1, 2, 4, 'minsum', 'pairs', 'brute'],
  });
  return forms;
}

// ---------------------------------------------------------------------------
// Filters: the five PNG row filters, and the per-row choice heuristics.
// ---------------------------------------------------------------------------

function filterRow(type: number, cur: Uint8Array, prev: Uint8Array | null, bpp: number, out: Uint8Array): void {
  const n = cur.length;
  if (type === 0) out.set(cur);
  else if (type === 1) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (i >= bpp ? cur[i - bpp] : 0);
  } else if (type === 2) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (prev === null ? 0 : prev[i]);
  } else if (type === 3) {
    for (let i = 0; i < n; i++) out[i] = cur[i] - (((i >= bpp ? cur[i - bpp] : 0) + (prev === null ? 0 : prev[i])) >> 1);
  } else {
    for (let i = 0; i < n; i++) {
      const a = i >= bpp ? cur[i - bpp] : 0;
      const b = prev === null ? 0 : prev[i];
      const c = prev !== null && i >= bpp ? prev[i - bpp] : 0;
      out[i] = cur[i] - paeth(a, b, c);
    }
  }
}

/** The sum of a filtered row's bytes read as signed (-128 to 127), absolute. */
function signedSum(row: Uint8Array): number {
  let s = 0;
  for (let i = 0; i < row.length; i++) {
    const v = row[i];
    s += v < 128 ? v : 256 - v;
  }
  return s;
}

/** How many distinct pairs of neighbouring bytes a filtered row holds. */
function pairsOf(row: Uint8Array, seen: Uint32Array, stamp: number): number {
  let n = 0;
  for (let i = 1; i < row.length; i++) {
    const pair = (row[i - 1] << 8) | row[i];
    if (seen[pair] !== stamp) {
      seen[pair] = stamp;
      n++;
    }
  }
  return n;
}

const BRUTE_CONTEXT = 32768;
const BRUTE_LEVEL = 4;

/**
 * The raw data of an image of `samples` (height rows of width x bpp samples),
 * each row behind its filter byte, by `choice`: a fixed filter type for every
 * row, or 'minsum', 'pairs' or 'brute' per row (the lower type on a tie).
 */
function filtered(samples: Uint8Array, width: number, height: number, bpp: number, choice: number | string): Uint8Array {
  const stride = width * bpp;
  const raw = new Uint8Array(height * (stride + 1));
  const trial = Array.from({ length: 5 }, (_, t) => {
    const row = new Uint8Array(stride + 1);
    row[0] = t;
    return row;
  });
  const seen = new Uint32Array(65536);
  let stamp = 0;
  for (let y = 0; y < height; y++) {
    const cur = samples.subarray(y * stride, (y + 1) * stride);
    const prev = y === 0 ? null : samples.subarray((y - 1) * stride, y * stride);
    const at = y * (stride + 1);
    if (typeof choice === 'number') {
      raw[at] = choice;
      filterRow(choice, cur, prev, bpp, raw.subarray(at + 1, at + 1 + stride));
      continue;
    }
    const before = raw.subarray(Math.max(0, at - BRUTE_CONTEXT), at);
    let type = 0;
    let best = Infinity;
    for (let t = 0; t < 5; t++) {
      filterRow(t, cur, prev, bpp, trial[t].subarray(1));
      let cost: number;
      if (choice === 'minsum') cost = signedSum(trial[t].subarray(1));
      else if (choice === 'pairs') cost = pairsOf(trial[t].subarray(1), seen, ++stamp);
      else {
        cost = deflateSync(trial[t], before.length === 0 ? { level: BRUTE_LEVEL, memLevel: 9 } : { level: BRUTE_LEVEL, memLevel: 9, dictionary: before }).length;
      }
      if (cost < best) {
        best = cost;
        type = t;
      }
    }
    raw.set(trial[type], at);
  }
  return raw;
}

// ---------------------------------------------------------------------------
// Optimal-parsing DEFLATE (zopfli-lite): a pure-JS encoder that writes a
// zlib stream for `data`, choosing its LZ77 parse by dynamic programming over
// true bit costs. A greedy lazy parse seeds realistic Huffman costs; one
// optimal pass follows. The emitted blocks are dynamic-Huffman, split at most
// every 100,000 input bytes, each block's tables built from its own tokens.
// Deterministic throughout: fixed chain caps, fixed block size, no clock.
// `deflateOptimal` returns the whole zlib stream, or null when its input is empty.
// ---------------------------------------------------------------------------

const WSIZE = 32768;
const HASH_BITS = 15;
const HASH_SIZE = 1 << HASH_BITS;
const HASH_MASK = HASH_SIZE - 1;
const MIN_MATCH = 3;
const MAX_MATCH = 258;
const DP_CHAIN = 32; // hash-chain candidates walked per position
const DP_KEEP = 2; // best candidates (by length) whose lengths are tried
const GOOD_LEN = 48; // a match this long stops the chain walk
const BLOCK_INPUT = 100000; // input bytes per emitted block, at most

const LEN_BASE = [3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115, 131, 163, 195, 227, 258];
const LEN_EXTRA = [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0];
const DIST_BASE = [1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537, 2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577];
const DIST_EXTRA = [0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13, 13];
/** The lengths at which a length code changes: the only match lengths worth trying. */
const LEN_STEPS = LEN_BASE.slice();

function lenCodeOf(len: number): number {
  let lo = 0;
  let hi = LEN_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (LEN_BASE[mid] <= len) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

function distCodeOf(dist: number): number {
  let lo = 0;
  let hi = DIST_BASE.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (DIST_BASE[mid] <= dist) lo = mid;
    else hi = mid - 1;
  }
  return lo;
}

function adler32(bytes: Uint8Array): number {
  let a = 1;
  let b = 0;
  for (let i = 0; i < bytes.length; ) {
    const end = Math.min(bytes.length, i + 5552);
    for (; i < end; i++) {
      a += bytes[i];
      b += a;
    }
    a %= 65521;
    b %= 65521;
  }
  return ((b << 16) | a) >>> 0;
}

/**
 * Optimal (length-limited to `maxLen`) Huffman code lengths for `freq`, by the
 * two-queue merge (optimal lengths), zlib's overflow fix when a length would
 * exceed `maxLen`, and the longest codes to the least frequent symbols.
 */
function huffmanLengths(freq: Uint32Array, maxLen: number): Uint8Array {
  const n = freq.length;
  const lengths = new Uint8Array(n);
  // Symbols with work to do, least frequent first (stable by symbol).
  const syms: number[] = [];
  for (let s = 0; s < n; s++) if (freq[s] > 0) syms.push(s);
  syms.sort((a, b) => freq[a] - freq[b] || a - b);
  if (syms.length === 0) return lengths;
  if (syms.length === 1) {
    lengths[syms[0]] = 1;
    return lengths;
  }
  // Two-queue merge: leaves in `syms` order, internal nodes in creation order.
  const dad = new Int32Array(n + syms.length);
  dad.fill(-1);
  const nodeFreq = new Float64Array(n + syms.length);
  for (const s of syms) nodeFreq[s] = freq[s];
  let q1 = 0; // next leaf
  let q2 = 0; // next internal node
  let next = n; // next internal node index
  const q2arr: number[] = [];
  const takeSmallest = (): number => {
    const a = q1 < syms.length ? nodeFreq[syms[q1]] : Infinity;
    const b = q2 < q2arr.length ? nodeFreq[q2arr[q2]] : Infinity;
    if (a <= b) return syms[q1++];
    return q2arr[q2++];
  };
  for (let k = 0; k < syms.length - 1; k++) {
    const x = takeSmallest();
    const y = takeSmallest();
    nodeFreq[next] = nodeFreq[x] + nodeFreq[y];
    dad[x] = next;
    dad[y] = next;
    q2arr.push(next);
    next++;
  }
  const root = next - 1;
  const depth = new Int32Array(n + syms.length);
  for (const s of syms) {
    let d = 0;
    let p = s;
    while (dad[p] !== -1) {
      d++;
      p = dad[p];
    }
    depth[s] = d;
  }
  void root;
  // bl_count per length; overflow fix (zlib's gen_bitlen) when one is too long.
  const blCount = new Int32Array(maxLen + 1);
  let maxUsed = 0;
  for (const s of syms) {
    const d = depth[s];
    if (d > maxLen) {
      // handled below by the overflow pass; count at maxLen for now
    }
    blCount[Math.min(d, maxLen)]++;
    if (d > maxUsed) maxUsed = d;
  }
  if (maxUsed <= maxLen) {
    for (const s of syms) lengths[s] = depth[s];
    return lengths;
  }
  // Count how many codes overflow, then move leaves down (zlib's fix).
  let overflow = 0;
  for (const s of syms) if (depth[s] > maxLen) overflow++;
  // Recompute bl_count from the optimal depths, capped at maxLen.
  blCount.fill(0);
  for (const s of syms) blCount[Math.min(depth[s], maxLen)]++;
  do {
    let bits = maxLen - 1;
    while (blCount[bits] === 0) bits--;
    blCount[bits]--;
    blCount[bits + 1] += 2;
    blCount[maxLen]--;
    overflow -= 2;
  } while (overflow > 0);
  // Longest codes to the least frequent symbols.
  let at = 0;
  for (let bits = maxLen; bits >= 1; bits--) {
    let m = blCount[bits];
    while (m-- > 0) lengths[syms[at++]] = bits;
  }
  return lengths;
}

/** Canonical Huffman codes for `lengths`: { codes, lengths } (codes reversed for output). */
function canonicalCodes(lengths: Uint8Array): { codes: Uint16Array; lengths: Uint8Array } {
  const maxLen = Math.max(0, ...lengths);
  const blCount = new Int32Array(maxLen + 1);
  for (const l of lengths) if (l > 0) blCount[l]++;
  const nextCode = new Int32Array(maxLen + 1);
  let code = 0;
  for (let bits = 1; bits <= maxLen; bits++) {
    code = (code + blCount[bits - 1]) << 1;
    nextCode[bits] = code;
  }
  const codes = new Uint16Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    if (l === 0) continue;
    codes[s] = nextCode[l]++;
  }
  // Reverse each code's bits (DEFLATE writes Huffman codes MSB-first within
  // the code, into a LSB-first stream).
  const rev = new Uint16Array(lengths.length);
  for (let s = 0; s < lengths.length; s++) {
    const l = lengths[s];
    let c = codes[s];
    let r = 0;
    for (let i = 0; i < l; i++) {
      r = (r << 1) | (c & 1);
      c >>>= 1;
    }
    rev[s] = r;
  }
  return { codes: rev, lengths };
}

class BitWriter {
  bytes: number[] = [];
  acc = 0;
  nbits = 0;
  write(value: number, bits: number): void {
    this.acc |= (value & ((1 << bits) - 1)) << this.nbits;
    this.nbits += bits;
    while (this.nbits >= 8) {
      this.bytes.push(this.acc & 0xff);
      this.acc >>>= 8;
      this.nbits -= 8;
    }
  }
  finish(): Uint8Array {
    if (this.nbits > 0) this.bytes.push(this.acc & 0xff);
    return Uint8Array.from(this.bytes);
  }
}

const CL_ORDER = [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15];

/** RLE of the lit+dist code lengths with codes 16/17/18: [symbol, extra, extraBits]. */
function rleLengths(lengths: Uint8Array): [number, number, number][] {
  const out: [number, number, number][] = [];
  let i = 0;
  while (i < lengths.length) {
    const v = lengths[i];
    let run = 1;
    while (i + run < lengths.length && lengths[i + run] === v) run++;
    if (v === 0) {
      let left = run;
      while (left >= 11) {
        const take = Math.min(left, 138);
        out.push([18, take - 11, 7]);
        left -= take;
      }
      if (left >= 3) {
        out.push([17, left - 3, 3]);
        left = 0;
      }
      while (left-- > 0) out.push([0, 0, 0]);
    } else {
      out.push([v, 0, 0]);
      let left = run - 1;
      while (left >= 3) {
        const take = Math.min(left, 6);
        out.push([16, take - 3, 2]);
        left -= take;
      }
      while (left-- > 0) out.push([v, 0, 0]);
    }
    i += run;
  }
  return out;
}

interface Token {
  lit: number; // <256: literal byte; 256: end (unused); >=257: length code index
  len: number; // match length (0 for literal)
  dist: number; // match distance (0 for literal)
}

/** Match length of data[a..] vs data[b..], at most `max`, word-wise when aligned. */
function matchLength(data: Uint8Array, u32: Uint32Array | null, a: number, b: number, max: number): number {
  let l = 0;
  if (u32 !== null && (a & 3) === 0 && (b & 3) === 0) {
    const aw = a >>> 2;
    const bw = b >>> 2;
    const words = max >>> 2;
    while (l < words && u32[aw + l] === u32[bw + l]) l++;
    l <<= 2;
  }
  while (l < max && data[a + l] === data[b + l]) l++;
  return l;
}

/** A word view of `data` for the match-length fast path, or null. */
function wordsOf(data: Uint8Array): Uint32Array | null {
  return data.byteOffset % 4 === 0 ? new Uint32Array(data.buffer, data.byteOffset, data.length >>> 2) : null;
}

/** The hash of the three bytes at `i`. */
function hashAt(data: Uint8Array, i: number): number {
  return ((data[i] << 10) ^ (data[i + 1] << 5) ^ data[i + 2]) & HASH_MASK;
}

/**
 * A greedy lazy parse (zlib-style): the longest match at each position, a
 * literal instead when the next position matches longer. Its only use is to
 * seed realistic Huffman costs for the optimal pass that follows.
 */
function greedyParse(data: Uint8Array): Token[] {
  const n = data.length;
  const u32 = wordsOf(data);
  const head = new Int32Array(HASH_SIZE);
  head.fill(-1);
  const prev = new Int32Array(n);
  prev.fill(-1);
  const tokens: Token[] = [];
  const longestAt = (i: number): { len: number; dist: number } => {
    let bestLen = 0;
    let bestDist = 0;
    if (i + MIN_MATCH > n) return { len: 0, dist: 0 };
    let cand = head[hashAt(data, i)];
    let walked = 0;
    while (cand !== -1 && walked < 128) {
      const dist = i - cand;
      if (dist > WSIZE) break;
      const len = matchLength(data, u32, cand, i, Math.min(MAX_MATCH, n - i));
      if (len > bestLen) {
        bestLen = len;
        bestDist = dist;
        if (len >= MAX_MATCH) break;
      }
      cand = prev[cand];
      walked++;
    }
    return { len: bestLen, dist: bestDist };
  };
  const insert = (i: number): void => {
    if (i + MIN_MATCH > n) return;
    const h = hashAt(data, i);
    prev[i] = head[h];
    head[h] = i;
  };
  let i = 0;
  while (i < n) {
    const cur = longestAt(i);
    if (cur.len >= MIN_MATCH) {
      const next = longestAt(i + 1);
      if (next.len > cur.len) {
        tokens.push({ lit: data[i], len: 0, dist: 0 });
        insert(i);
        i++;
        continue;
      }
      tokens.push({ lit: 257 + lenCodeOf(cur.len), len: cur.len, dist: cur.dist });
      for (let k = 0; k < cur.len; k++) insert(i + k);
      i += cur.len;
    } else {
      tokens.push({ lit: data[i], len: 0, dist: 0 });
      insert(i);
      i++;
    }
  }
  return tokens;
}

/** Bit costs implied by a token stream's Huffman lengths. */
function costsOf(tokens: Token[]): { litCost: Float64Array; lenCost: Float64Array; distCost: Float64Array } {
  const { lit, dist } = lengthsOf(tokens);
  const litCost = new Float64Array(288);
  for (let s = 0; s < 288; s++) litCost[s] = s < lit.length && lit[s] > 0 ? lit[s] : 15;
  const lenCost = new Float64Array(259);
  for (let l = 3; l <= 258; l++) lenCost[l] = litCost[257 + lenCodeOf(l)] + LEN_EXTRA[lenCodeOf(l)];
  const distCost = new Float64Array(WSIZE + 1);
  for (let d = 1; d <= WSIZE; d++) {
    const dc = distCodeOf(d);
    distCost[d] = (dc < dist.length && dist[dc] > 0 ? dist[dc] : 15) + DIST_EXTRA[dc];
  }
  return { litCost, lenCost, distCost };
}

/**
 * One optimal-parse pass over `data` with the given bit costs. Returns the
 * token stream (literals and matches) of least total cost.
 */
function optimalParse(data: Uint8Array, litCost: Float64Array, lenCost: Float64Array, distCost: Float64Array): Token[] {
  const n = data.length;
  const u32 = wordsOf(data);
  const cost = new Float64Array(n + 1);
  cost.fill(Infinity);
  cost[0] = 0;
  const choiceLen = new Int32Array(n + 1); // 0 = literal, else match length
  const choiceDist = new Int32Array(n + 1);
  const head = new Int32Array(HASH_SIZE);
  head.fill(-1);
  const prev = new Int32Array(n);
  prev.fill(-1);

  for (let i = 0; i < n; i++) {
    const ci = cost[i];
    if (ci !== Infinity) {
      // Literal.
      const lc = ci + litCost[data[i]];
      if (lc < cost[i + 1]) {
        cost[i + 1] = lc;
        choiceLen[i + 1] = 0;
      }
      // Matches, when at least 3 bytes remain.
      if (i + MIN_MATCH <= n) {
        const h = hashAt(data, i);
        let cand = head[h];
        // Best few candidates by length (smallest distance on a tie).
        const best: { len: number; dist: number }[] = [];
        let walked = 0;
        while (cand !== -1 && walked < DP_CHAIN) {
          const dist = i - cand;
          if (dist > WSIZE) break;
          const maxLen = Math.min(MAX_MATCH, n - i);
          const len = matchLength(data, u32, cand, i, maxLen);
          if (len >= MIN_MATCH) {
            best.push({ len, dist });
            if (len >= GOOD_LEN) break;
          }
          cand = prev[cand];
          walked++;
        }
        best.sort((a, b) => b.len - a.len || a.dist - b.dist);
        const tried = new Set<number>();
        for (let k = 0; k < Math.min(DP_KEEP, best.length); k++) {
          const { len, dist } = best[k];
          if (tried.has(dist)) continue;
          tried.add(dist);
          const dc = distCost[dist];
          for (const step of LEN_STEPS) {
            if (step > len) break;
            const l = step === 258 ? len : step;
            if (l < MIN_MATCH || l > len) continue;
            const nc = ci + lenCost[l] + dc;
            if (nc < cost[i + l]) {
              cost[i + l] = nc;
              choiceLen[i + l] = l;
              choiceDist[i + l] = dist;
            }
          }
          // The match's own full length, when it is not a code boundary.
          if (!LEN_STEPS.includes(len)) {
            const nc = ci + lenCost[len] + dc;
            if (nc < cost[i + len]) {
              cost[i + len] = nc;
              choiceLen[i + len] = len;
              choiceDist[i + len] = dist;
            }
          }
        }
      }
    }
    // Insert this position into its hash chain.
    if (i + MIN_MATCH <= n) {
      const h = hashAt(data, i);
      prev[i] = head[h];
      head[h] = i;
    }
  }
  // Backtrack.
  const tokens: Token[] = [];
  let i = n;
  while (i > 0) {
    const l = choiceLen[i];
    if (l === 0) {
      tokens.push({ lit: data[i - 1], len: 0, dist: 0 });
      i -= 1;
    } else {
      tokens.push({ lit: 257 + lenCodeOf(l), len: l, dist: choiceDist[i] });
      i -= l;
    }
  }
  tokens.reverse();
  return tokens;
}

/** Code lengths implied by a token stream (lit/len over 288, dist over 30). */
function lengthsOf(tokens: Token[]): { lit: Uint8Array; dist: Uint8Array } {
  const lf = new Uint32Array(288);
  const df = new Uint32Array(30);
  for (const t of tokens) {
    if (t.len === 0) lf[t.lit]++;
    else {
      lf[t.lit]++;
      df[distCodeOf(t.dist)]++;
    }
  }
  lf[256]++; // end of block
  const lit = huffmanLengths(lf, 15);
  // A literal alphabet with a single used symbol needs a dummy second code.
  let used = 0;
  for (let s = 0; s < 288; s++) if (lit[s] > 0) used++;
  if (used < 2) {
    for (let s = 0; s < 288; s++) {
      if (lit[s] === 0) {
        lit[s] = 1;
        break;
      }
    }
  }
  let dist: Uint8Array;
  let dUsed = 0;
  for (let s = 0; s < 30; s++) if (df[s] > 0) dUsed++;
  if (dUsed === 0) {
    dist = new Uint8Array(1);
    dist[0] = 1;
  } else {
    dist = huffmanLengths(df, 15);
    // Trim trailing zero lengths (HDIST counts them).
    let last = 0;
    for (let s = 0; s < 30; s++) if (dist[s] > 0) last = s + 1;
    dist = dist.slice(0, Math.max(1, last));
  }
  // Trim trailing zero lengths of the literal alphabet (HLIT counts them).
  let lLast = 257;
  for (let s = 256; s < 288; s++) if (lit[s] > 0) lLast = s + 1;
  return { lit: lit.slice(0, Math.max(257, lLast)), dist };
}

/** Emit one dynamic-Huffman block of `tokens` (BFINAL by `last`). */
function emitBlock(w: BitWriter, tokens: Token[], last: boolean): void {
  const { lit, dist } = lengthsOf(tokens);
  const litC = canonicalCodes(lit);
  const distC = canonicalCodes(dist);
  const both = new Uint8Array(lit.length + dist.length);
  both.set(lit);
  both.set(dist, lit.length);
  const rle = rleLengths(both);
  const cf = new Uint32Array(19);
  for (const [s] of rle) cf[s]++;
  const clLen = huffmanLengths(cf, 7);
  const clC = canonicalCodes(clLen);
  let hclen = 19;
  while (hclen > 4 && clLen[CL_ORDER[hclen - 1]] === 0) hclen--;
  w.write(last ? 1 : 0, 1);
  w.write(2, 2); // dynamic Huffman
  w.write(lit.length - 257, 5);
  w.write(dist.length - 1, 5);
  w.write(hclen - 4, 4);
  for (let k = 0; k < hclen; k++) w.write(clLen[CL_ORDER[k]], 3);
  for (const [s, extra, bits] of rle) {
    w.write(clC.codes[s], clC.lengths[s]);
    if (bits > 0) w.write(extra, bits);
  }
  for (const t of tokens) {
    if (t.len === 0) {
      w.write(litC.codes[t.lit], litC.lengths[t.lit]);
    } else {
      const lc = lenCodeOf(t.len);
      w.write(litC.codes[257 + lc], litC.lengths[257 + lc]);
      if (LEN_EXTRA[lc] > 0) w.write(t.len - LEN_BASE[lc], LEN_EXTRA[lc]);
      const dc = distCodeOf(t.dist);
      w.write(distC.codes[dc], distC.lengths[dc]);
      if (DIST_EXTRA[dc] > 0) w.write(t.dist - DIST_BASE[dc], DIST_EXTRA[dc]);
    }
  }
  w.write(litC.codes[256], litC.lengths[256]); // end of block
}

/** The optimal-parse zlib stream of `data`, or null for empty input. */
function deflateOptimal(data: Uint8Array): Uint8Array | null {
  if (data.length === 0) return null;
  // Seed realistic bit costs from a greedy parse, then one optimal pass.
  const greedy = greedyParse(data);
  const { litCost, lenCost, distCost } = costsOf(greedy);
  const tokens = optimalParse(data, litCost, lenCost, distCost);
  // Split into blocks and emit.
  const w = new BitWriter();
  let at = 0; // token index
  let used = 0; // input bytes in the current block
  let start = 0;
  const flush = (last: boolean): void => {
    emitBlock(w, tokens.slice(start, at), last);
    start = at;
    used = 0;
  };
  while (at < tokens.length) {
    const t = tokens[at];
    const take = t.len === 0 ? 1 : t.len;
    if (used > 0 && used + take > BLOCK_INPUT) flush(false);
    used += take;
    at++;
  }
  flush(true);
  const body = w.finish();
  const out = new Uint8Array(2 + body.length + 4);
  out[0] = 0x78;
  out[1] = 0x9c;
  out.set(body, 2);
  const view = new DataView(out.buffer);
  view.setUint32(2 + body.length, adler32(data));
  return out;
}

// ---------------------------------------------------------------------------
// Screen: the smallest form + filter choice, then the smallest final stream.
// ---------------------------------------------------------------------------

const SCREEN = Object.freeze({ level: 6, memLevel: 8, strategy: constants.Z_DEFAULT_STRATEGY });

const chunkBytes = (form: Form): number =>
  (form.plte === null ? 0 : 12 + form.plte.length) + (form.trns === null ? 0 : 12 + form.trns.length);

interface Candidate {
  form: Form;
  choice: number | string;
  data: Uint8Array;
  zlib: Uint8Array;
  bytes: number;
}

/** The screen's winner for an image: its form, filter choice and filtered data. */
function screen(rgba: Uint8Array, width: number, height: number): Candidate {
  let best: Candidate | null = null;
  for (const form of formsOf(rgba)) {
    for (const choice of form.filters) {
      const data = filtered(form.samples, width, height, form.bpp, choice);
      const zlib = deflateSync(data, SCREEN);
      const bytes = zlib.length + chunkBytes(form);
      if (best === null || bytes < best.bytes) {
        best = { form, choice, data, zlib: new Uint8Array(zlib.buffer, zlib.byteOffset, zlib.length), bytes };
      }
    }
  }
  return best as Candidate;
}

/** The PNG of an image of `form` whose IDAT holds the stream `idat`. */
function pngOfForm(width: number, height: number, form: Form, idat: Uint8Array): Uint8Array {
  const chunks: [string, Uint8Array][] = [['IHDR', ihdrOf(width, height, form.colourType)]];
  if (form.plte !== null) chunks.push(['PLTE', form.plte]);
  if (form.trns !== null) chunks.push(['tRNS', form.trns]);
  chunks.push(['IDAT', idat]);
  chunks.push(['IEND', new Uint8Array(0)]);
  return pngOf(chunks);
}

/** The smallest PNG of an image: the screen's winner, its best final stream. */
function squeeze(rgba: Uint8Array, width: number, height: number): Uint8Array {
  const win = screen(rgba, width, height);
  let best: Uint8Array = win.zlib;
  // zlib level 9, three strategies.
  for (const strategy of [constants.Z_DEFAULT_STRATEGY, constants.Z_FILTERED, constants.Z_HUFFMAN_ONLY]) {
    const z = deflateSync(win.data, { level: 9, memLevel: 9, strategy });
    if (z.length < best.length) best = new Uint8Array(z.buffer, z.byteOffset, z.length);
  }
  // The optimal-parsing encoder, when it writes fewer bytes.
  const opt = deflateOptimal(win.data);
  if (opt !== null && opt.length < best.length) best = opt;
  const png = pngOfForm(width, height, win.form, best);
  // Safety: the file must decode back to exactly this image; otherwise fall
  // back to the screened zlib stream, which is known good.
  const back = decodePng(png);
  if (!back.ok || back.width !== width || back.height !== height || !back.rgba.every((v, i) => v === rgba[i])) {
    return pngOfForm(width, height, win.form, win.zlib);
  }
  return png;
}

// ---------------------------------------------------------------------------
// Entrypoint: every /input/<id>/image.png answered at /output/<id>/image.png.
// ---------------------------------------------------------------------------

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

for (const id of readdirSync(I).sort()) {
  const image = decodePng(new Uint8Array(readFileSync(join(I, id, 'image.png'))));
  if (!image.ok) throw new Error(`${id}/image.png: unreadable`);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'image.png'), squeeze(image.rgba, image.width, image.height));
}
