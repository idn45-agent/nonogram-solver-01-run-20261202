// Nonogram solver for make.fun nonogram-solver-01-run-20261202 (v3).
// CDCL SAT (block-start encoding, VSIDS with marginal phases, Glucose restarts,
// LBD clause management, learnt minimization, failed-literal probing) + exact
// incremental bitset line-solver theory propagation deriving forced cells and
// impossible block starts, with DP-cut explanations. Deterministic conflict
// budgets (work units, never wall-clock): two runs are byte-identical.
import { readFileSync, writeFileSync, mkdirSync, readdirSync } from 'node:fs';
import { join } from 'node:path';
const UNK = 0, FIL = 1, EMP = 2;
function readPuzzle(text) { const lines = text.trim().split('\n'); const [W, H] = lines[0].split(' ').map(Number); const clue = l => l.trim() === '0' ? [] : l.trim().split(' ').map(Number); return { W, H, rows: lines.slice(1, 1 + H).map(clue), cols: lines.slice(1 + H, 1 + H + W).map(clue) }; }
function lineClueOf(arr, off, stride, L) { const o = []; let r = 0; for (let i = 0; i < L; i++) { if (arr[off + i * stride] === FIL) r++; else if (r) { o.push(r); r = 0; } } if (r) o.push(r); return o; }
function verify(P, g) { for (let y = 0; y < P.H; y++) { const c = lineClueOf(g, y * P.W, 1, P.W); if (c.length !== P.rows[y].length || c.some((v, i) => v !== P.rows[y][i])) return false; } for (let x = 0; x < P.W; x++) { const c = lineClueOf(g, x, P.W, P.H); if (c.length !== P.cols[x].length || c.some((v, i) => v !== P.cols[x][i])) return false; } return true; }

// Bitset line solver + explanation extraction. L <= 70 -> 3 uint32 words (bits 0..70+).
// Bit i of a position bitset = "next cell index i". Bit i of cell masks = cell i.


// scratch
const _Fm = new Uint32Array(80 * 3);
const _Bm = new Uint32Array(80 * 3);
const _tmp = new Uint32Array(3);
const _tmp2 = new Uint32Array(3);
const _cov = new Uint32Array(3);
const _plChanged = new Uint8Array(96);
const _fChanged = new Uint8Array(97);
const _bChanged = new Uint8Array(97);
const _ce = new Uint32Array(3);
const _M = new Uint32Array(7 * 3); // skip masks M1,M2,M4,... per word layout [step][word]
const _Mr = new Uint32Array(7 * 3); // reverse skip masks

function bsSet(a, off, i) { a[off + (i >> 5)] |= (1 << (i & 31)); }
function bsGet(a, off, i) { return (a[off + (i >> 5)] >>> (i & 31)) & 1; }
// dst |= src << s (s in 0..70), words at offsets doff/soff in (possibly same) arrays
function bsShlOr(dst, doff, src, soff, s) {
  const ws = s >> 5, bs = s & 31;
  for (let w = 2; w >= 0; w--) {
    const sw = w - ws;
    if (sw < 0) continue;
    let v = src[soff + sw] << bs;
    if (bs && sw > 0) v |= src[soff + sw - 1] >>> (32 - bs);
    dst[doff + w] |= v >>> 0;
  }
}
// dst = src >> s
function bsShr(dst, doff, src, soff, s) {
  const ws = s >> 5, bs = s & 31;
  for (let w = 0; w < 3; w++) {
    const sw = w + ws;
    if (sw > 2) { dst[doff + w] = 0; continue; }
    let v = src[soff + sw] >>> bs;
    if (bs && sw < 2) v |= src[soff + sw + 1] << (32 - bs);
    dst[doff + w] = v >>> 0;
  }
}
function bsAnd(dst, doff, a, aoff, b, boff) { for (let w = 0; w < 3; w++) dst[doff + w] = (a[aoff + w] & b[boff + w]) >>> 0; }
function bsOr(dst, doff, a, aoff, b, boff) { for (let w = 0; w < 3; w++) dst[doff + w] = (a[aoff + w] | b[boff + w]) >>> 0; }
function bsCopy(dst, doff, src, soff) { for (let w = 0; w < 3; w++) dst[doff + w] = src[soff + w]; }

// Build skip masks from filMask (3 words at foff in fm): M1 bit i+1 = cell i not FIL.
function buildSkipMasks(fm, foff) {
  // M1 = (~filMask) << 1
  _M[0] = ((~fm[foff]) << 1) >>> 0;
  _M[1] = (((~fm[foff + 1]) << 1) | ((~fm[foff]) >>> 31)) >>> 0;
  _M[2] = (((~fm[foff + 2]) << 1) | ((~fm[foff + 1]) >>> 31)) >>> 0;
  for (let s = 1; s < 7; s++) {
    const step = 1 << (s - 1);
    // M_{2s} = M_s & (M_s << step)
    _tmp[0] = _tmp[1] = _tmp[2] = 0;
    bsShlOr(_tmp, 0, _M, (s - 1) * 3, step);
    bsAnd(_M, s * 3, _M, (s - 1) * 3, _tmp, 0);
  }
  // reverse masks: Mr1 bit i = cell i not FIL (for backward closure: x |= (x>>1) & Mr1)
  _Mr[0] = (~fm[foff]) >>> 0; _Mr[1] = (~fm[foff + 1]) >>> 0; _Mr[2] = (~fm[foff + 2]) >>> 0;
  for (let s = 1; s < 7; s++) {
    const step = 1 << (s - 1);
    bsShr(_tmp, 0, _Mr, (s - 1) * 3, step);
    bsAnd(_Mr, s * 3, _Mr, (s - 1) * 3, _tmp, 0);
  }
}
// forward skip closure in place on bitset at (a,off): x |= (x<<1)&M1; x |= (x<<2)&M2; ...
function skipClosureF(a, off) {
  for (let s = 0; s < 7; s++) {
    _tmp[0] = _tmp[1] = _tmp[2] = 0;
    bsShlOr(_tmp, 0, a, off, 1 << s);
    bsAnd(_tmp2, 0, _tmp, 0, _M, s * 3);
    const n0 = (a[off] | _tmp2[0]) >>> 0, n1 = (a[off + 1] | _tmp2[1]) >>> 0, n2 = (a[off + 2] | _tmp2[2]) >>> 0;
    if (n0 === a[off] && n1 === a[off + 1] && n2 === a[off + 2]) break;
    a[off] = n0; a[off + 1] = n1; a[off + 2] = n2;
  }
}
function skipClosureB(a, off) {
  for (let s = 0; s < 7; s++) {
    bsShr(_tmp, 0, a, off, 1 << s);
    bsAnd(_tmp2, 0, _tmp, 0, _Mr, s * 3);
    const n0 = (a[off] | _tmp2[0]) >>> 0, n1 = (a[off + 1] | _tmp2[1]) >>> 0, n2 = (a[off + 2] | _tmp2[2]) >>> 0;
    if (n0 === a[off] && n1 === a[off + 1] && n2 === a[off + 2]) break;
    a[off] = n0; a[off + 1] = n1; a[off + 2] = n2;
  }
}
function maskBits(a, off, maxBit) { // clear bits > maxBit
  for (let w = 0; w < 3; w++) {
    const lo = w * 32;
    if (lo > maxBit) a[off + w] = 0;
    else if (lo + 31 > maxBit) a[off + w] &= (maxBit - lo === 31 ? 0xFFFFFFFF : ((1 << (maxBit - lo + 1)) - 1)) >>> 0;
  }
}
// placeable bitset for block length len: bit i = cells i..i+len-1 not EMP and (i+len==L or cell i+len not FIL), i<=L-len.
// fm/em: fil/emp masks (3 words at offset 0 in given arrays). Result in dst (3 words).
const _notEmp = new Uint32Array(3);
function placeable(dst, fm, em, len, L) {
  _notEmp[0] = (~em[0]) >>> 0; _notEmp[1] = (~em[1]) >>> 0; _notEmp[2] = (~em[2]) >>> 0;
  bsCopy(dst, 0, _notEmp, 0);
  for (let s = 1; s < len; s++) {
    bsShr(_tmp, 0, _notEmp, 0, s);
    bsAnd(dst, 0, dst, 0, _tmp, 0);
  }
  // separator: cell i+len not FIL -> clear bit i if filMask bit i+len set
  bsShr(_tmp, 0, fm, 0, len);
  for (let w = 0; w < 3; w++) dst[w] = (dst[w] & ~_tmp[w]) >>> 0;
  maskBits(dst, 0, L - len);
}
// smear src bits rightward by len (each bit sets itself + next len-1). Result in dst.
function smear(dst, src, len) {
  bsCopy(dst, 0, src, 0);
  let remaining = len - 1, step = 1;
  while (remaining > 0) {
    const take = Math.min(step, remaining);
    bsShlOr(dst, 0, dst, 0, take);
    remaining -= take; step *= 2;
  }
}

const _fm = new Uint32Array(3), _em = new Uint32Array(3);
const _plAll = new Uint32Array(80 * 3);
const _plAllR = new Uint32Array(80 * 3);
const _pl = new Uint32Array(3), _st = new Uint32Array(3), _vs = new Uint32Array(3), _sm = new Uint32Array(3);
// Bitset line solver: line = Int8Array values, out = Int8Array forced values. Returns feasible bool.
// Also leaves F/B tables in _Fm/_Bm and masks in _fm/_em for explanation extraction.



const _Msk = new Uint32Array(7 * 3);
const _MskR = new Uint32Array(7 * 3);



function buildMasks(fm0, fm1, fm2) {
  _Msk[0] = ((~fm0) << 1) >>> 0;
  _Msk[1] = (((~fm1) << 1) | ((~fm0) >>> 31)) >>> 0;
  _Msk[2] = (((~fm2) << 1) | ((~fm1) >>> 31)) >>> 0;
  for (let s = 1; s < 7; s++) {
    const step = 1 << (s - 1), po = (s - 1) * 3, o = s * 3;
    const ws = step >> 5, bs = step & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t0 = (_Msk[po] << bs) >>> 0; t1 = ((_Msk[po + 1] << bs) | (bs ? _Msk[po] >>> (32 - bs) : 0)) >>> 0; t2 = ((_Msk[po + 2] << bs) | (bs ? _Msk[po + 1] >>> (32 - bs) : 0)) >>> 0; }
    else if (ws === 1) { t1 = (_Msk[po] << bs) >>> 0; t2 = ((_Msk[po + 1] << bs) | (bs ? _Msk[po] >>> (32 - bs) : 0)) >>> 0; }
    else { t2 = (_Msk[po] << bs) >>> 0; }
    _Msk[o] = (_Msk[po] & t0) >>> 0; _Msk[o + 1] = (_Msk[po + 1] & t1) >>> 0; _Msk[o + 2] = (_Msk[po + 2] & t2) >>> 0;
  }
  _MskR[0] = (~fm0) >>> 0; _MskR[1] = (~fm1) >>> 0; _MskR[2] = (~fm2) >>> 0;
  for (let s = 1; s < 7; s++) {
    const step = 1 << (s - 1), po = (s - 1) * 3, o = s * 3;
    const ws = step >> 5, bs = step & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t2 = (_MskR[po + 2] >>> bs) >>> 0; t1 = ((_MskR[po + 1] >>> bs) | (bs ? _MskR[po + 2] << (32 - bs) : 0)) >>> 0; t0 = ((_MskR[po] >>> bs) | (bs ? _MskR[po + 1] << (32 - bs) : 0)) >>> 0; }
    else if (ws === 1) { t0 = ((_MskR[po + 1] >>> bs) | (bs ? _MskR[po + 2] << (32 - bs) : 0)) >>> 0; t1 = (_MskR[po + 2] >>> bs) >>> 0; }
    else { t0 = (_MskR[po + 2] >>> bs) >>> 0; }
    _MskR[o] = (_MskR[po] & t0) >>> 0; _MskR[o + 1] = (_MskR[po + 1] & t1) >>> 0; _MskR[o + 2] = (_MskR[po + 2] & t2) >>> 0;
  }
}
function closureF(off, L) {
  let x0 = _Fm[off], x1 = _Fm[off + 1], x2 = _Fm[off + 2];
  for (let s = 0; s < 7; s++) {
    const sh = 1 << s, mo = s * 3;
    const ws = sh >> 5, bs = sh & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t0 = (x0 << bs) >>> 0; t1 = ((x1 << bs) | (bs ? x0 >>> (32 - bs) : 0)) >>> 0; t2 = ((x2 << bs) | (bs ? x1 >>> (32 - bs) : 0)) >>> 0; }
    else if (ws === 1) { t1 = (x0 << bs) >>> 0; t2 = ((x1 << bs) | (bs ? x0 >>> (32 - bs) : 0)) >>> 0; }
    else { t2 = (x0 << bs) >>> 0; }
    const n0 = (x0 | (t0 & _Msk[mo])) >>> 0, n1 = (x1 | (t1 & _Msk[mo + 1])) >>> 0, n2 = (x2 | (t2 & _Msk[mo + 2])) >>> 0;
    if (n0 === x0 && n1 === x1 && n2 === x2) break;
    x0 = n0; x1 = n1; x2 = n2;
  }
  if (L < 32) { x0 &= (L === 31 ? 0xFFFFFFFF : ((1 << (L + 1)) - 1)) >>> 0; x1 = 0; x2 = 0; }
  else if (L < 64) { x1 &= (L === 63 ? 0xFFFFFFFF : ((1 << (L - 31)) - 1)) >>> 0; x2 = 0; }
  else { x2 &= ((1 << (L - 63)) - 1) >>> 0; }
  _Fm[off] = x0 >>> 0; _Fm[off + 1] = x1 >>> 0; _Fm[off + 2] = x2 >>> 0;
}
function closureB(off, L) {
  let x0 = _Bm[off], x1 = _Bm[off + 1], x2 = _Bm[off + 2];
  for (let s = 0; s < 7; s++) {
    const sh = 1 << s, mo = s * 3;
    const ws = sh >> 5, bs = sh & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t2 = x2 >>> bs; t1 = (x1 >>> bs) | (bs ? x2 << (32 - bs) : 0); t0 = (x0 >>> bs) | (bs ? x1 << (32 - bs) : 0); }
    else if (ws === 1) { t0 = (x1 >>> bs) | (bs ? x2 << (32 - bs) : 0); t1 = x2 >>> bs; }
    else { t0 = x2 >>> bs; }
    const n0 = (x0 | (t0 & _MskR[mo])) >>> 0, n1 = (x1 | (t1 & _MskR[mo + 1])) >>> 0, n2 = (x2 | (t2 & _MskR[mo + 2])) >>> 0;
    if (n0 === x0 && n1 === x1 && n2 === x2) break;
    x0 = n0; x1 = n1; x2 = n2;
  }
  if (L < 32) { x0 &= (L === 31 ? 0xFFFFFFFF : ((1 << (L + 1)) - 1)) >>> 0; x1 = 0; x2 = 0; }
  else if (L < 64) { x1 &= (L === 63 ? 0xFFFFFFFF : ((1 << (L - 31)) - 1)) >>> 0; x2 = 0; }
  else { x2 &= ((1 << (L - 63)) - 1) >>> 0; }
  _Bm[off] = x0 >>> 0; _Bm[off + 1] = x1 >>> 0; _Bm[off + 2] = x2 >>> 0;
}
function computePlaceable(j, len, L, fm0, fm1, fm2, ne0, ne1, ne2) {
  const o = j * 3;
  let p0 = ne0, p1 = ne1, p2 = ne2;
  for (let s = 1; s < len; s++) {
    const ws = s >> 5, bs = s & 31;
    let t0, t1, t2;
    if (ws === 0) { t2 = ne2 >>> bs; t1 = (ne1 >>> bs) | (bs ? ne2 << (32 - bs) : 0); t0 = (ne0 >>> bs) | (bs ? ne1 << (32 - bs) : 0); }
    else if (ws === 1) { t0 = (ne1 >>> bs) | (bs ? ne2 << (32 - bs) : 0); t1 = ne2 >>> bs; t2 = 0; }
    else { t0 = ne2 >>> bs; t1 = 0; t2 = 0; }
    p0 &= t0; p1 &= t1; p2 &= t2;
  }
  {
    const ws = len >> 5, bs = len & 31;
    let t0, t1, t2;
    if (ws === 0) { t2 = fm2 >>> bs; t1 = (fm1 >>> bs) | (bs ? fm2 << (32 - bs) : 0); t0 = (fm0 >>> bs) | (bs ? fm1 << (32 - bs) : 0); }
    else if (ws === 1) { t0 = (fm1 >>> bs) | (bs ? fm2 << (32 - bs) : 0); t1 = fm2 >>> bs; t2 = 0; }
    else { t0 = fm2 >>> bs; t1 = 0; t2 = 0; }
    p0 &= ~t0; p1 &= ~t1; p2 &= ~t2;
  }
  const maxBit = L - len;
  if (maxBit < 32) { p0 &= (maxBit === 31 ? 0xFFFFFFFF : ((1 << (maxBit + 1)) - 1)) >>> 0; p1 = 0; p2 = 0; }
  else if (maxBit < 64) { p1 &= (maxBit === 63 ? 0xFFFFFFFF : ((1 << (maxBit - 31)) - 1)) >>> 0; p2 = 0; }
  else { p2 &= ((1 << (maxBit - 63)) - 1) >>> 0; }
  _plAll[o] = p0 >>> 0; _plAll[o + 1] = p1 >>> 0; _plAll[o + 2] = p2 >>> 0;
}
// cache: {fm:[3], em:[3], F, B, pl, smear (k*3), sepCE (k*3), skipCE ((k+1)*3), buf, out, feasible, lo:[], slack}
function solveLineCached(line, L, clue, out, cache) {
  const k = clue.length;
  let fm0 = 0, fm1 = 0, fm2 = 0, em0 = 0, em1 = 0, em2 = 0;
  for (let i = 0; i < L; i++) {
    const v = line[i];
    if (v === FIL) { if (i < 32) fm0 |= (1 << i); else if (i < 64) fm1 |= (1 << (i - 32)); else fm2 |= (1 << (i - 64)); }
    else if (v === EMP) { if (i < 32) em0 |= (1 << i); else if (i < 64) em1 |= (1 << (i - 32)); else em2 |= (1 << (i - 64)); }
  }
  fm0 >>>= 0; fm1 >>>= 0; fm2 >>>= 0; em0 >>>= 0; em1 >>>= 0; em2 >>>= 0;
  const ne0 = (~em0) >>> 0, ne1 = (~em1) >>> 0, ne2 = (~em2) >>> 0;
  const haveCache = cache && cache.k === k;
  const cacheValidB = haveCache && cache.validB;
  // changed cell range vs cache.buf
  let d0 = L, d1 = -1;
  if (haveCache) {
    for (let i = 0; i < L; i++) if (line[i] !== cache.buf[i]) { if (i < d0) d0 = i; d1 = i; }
    if (d1 < 0) {
      // identical state: restore tables + out
      _Fm.set(cache.F.subarray(0, (k + 1) * 3));
      _Bm.set(cache.B.subarray(0, (k + 1) * 3));
      _plAll.set(cache.pl.subarray(0, k * 3));
      out.set(cache.out.subarray(0, L));
      return cache.feasible;
    }
  }
  const fmChanged = haveCache && (fm0 !== cache.fm[0] || fm1 !== cache.fm[1] || fm2 !== cache.fm[2]);
  buildMasks(fm0, fm1, fm2);
  // block lo positions + slack
  let loArr, slack;
  if (haveCache) { loArr = cache.lo; slack = cache.slack; }
  else {
    loArr = new Int32Array(k);
    let acc = 0, tot = 0;
    for (let j = 0; j < k; j++) { loArr[j] = acc; acc += clue[j] + 1; tot += clue[j]; }
    slack = L - tot - (k - 1);
  }
  // placeable per block (incremental)
  const plChanged = _plChanged; plChanged.fill(0, 0, k);
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    let recompute = !haveCache;
    if (haveCache) {
      const r0 = loArr[j], r1 = loArr[j] + slack + len;
      if (d1 >= r0 && d0 <= r1) recompute = true;
    }
    if (recompute) {
      computePlaceable(j, len, L, fm0, fm1, fm2, ne0, ne1, ne2);
      plChanged[j] = 1;
    } else {
      _plAll[j * 3] = cache.pl[j * 3]; _plAll[j * 3 + 1] = cache.pl[j * 3 + 1]; _plAll[j * 3 + 2] = cache.pl[j * 3 + 2];
    }
  }
  // F forward (incremental)
  const fChanged = _fChanged; fChanged.fill(0, 0, k + 1);
  _Fm.fill(0, 0, (k + 1) * 3);
  _Fm[0] = 1;
  closureF(0, L);
  if (haveCache) fChanged[0] = (_Fm[0] !== cache.F[0] || _Fm[1] !== cache.F[1] || _Fm[2] !== cache.F[2]) ? 1 : 0;
  else fChanged[0] = 1;
  for (let j = 0; j < k; j++) {
    const len = clue[j], fo = j * 3, no = (j + 1) * 3, po = j * 3;
    if (haveCache && !fmChanged && !fChanged[j] && !plChanged[j]) {
      _Fm[no] = cache.F[no]; _Fm[no + 1] = cache.F[no + 1]; _Fm[no + 2] = cache.F[no + 2];
      fChanged[j + 1] = 0;
      continue;
    }
    const s0 = _Fm[fo] & _plAll[po], s1 = _Fm[fo + 1] & _plAll[po + 1], s2 = _Fm[fo + 2] & _plAll[po + 2];
    const sh = len + 1, ws = sh >> 5, bs = sh & 31;
    let n0 = 0, n1 = 0, n2 = 0;
    if (ws === 0) { n0 = (s0 << bs) >>> 0; n1 = ((s1 << bs) | (bs ? s0 >>> (32 - bs) : 0)) >>> 0; n2 = ((s2 << bs) | (bs ? s1 >>> (32 - bs) : 0)) >>> 0; }
    else if (ws === 1) { n1 = (s0 << bs) >>> 0; n2 = ((s1 << bs) | (bs ? s0 >>> (32 - bs) : 0)) >>> 0; }
    else { n2 = (s0 << bs) >>> 0; }
    const eb = L - len;
    const hasEnd = eb < 32 ? (s0 >>> eb) & 1 : eb < 64 ? (s1 >>> (eb - 32)) & 1 : (s2 >>> (eb - 64)) & 1;
    if (hasEnd) { if (L < 32) n0 |= (1 << L); else if (L < 64) n1 |= (1 << (L - 32)); else n2 |= (1 << (L - 64)); }
    _Fm[no] = n0 >>> 0; _Fm[no + 1] = n1 >>> 0; _Fm[no + 2] = n2 >>> 0;
    closureF(no, L);
    fChanged[j + 1] = haveCache ? ((_Fm[no] !== cache.F[no] || _Fm[no + 1] !== cache.F[no + 1] || _Fm[no + 2] !== cache.F[no + 2]) ? 1 : 0) : 1;
    if ((_Fm[no] | _Fm[no + 1] | _Fm[no + 2]) === 0) {
      storeCache(cache, line, L, k, fm0, fm1, fm2, em0, em1, em2, loArr, slack, out, false);
      return false;
    }
  }
  const kBit = L < 32 ? (_Fm[k * 3] >>> L) & 1 : L < 64 ? (_Fm[k * 3 + 1] >>> (L - 32)) & 1 : (_Fm[k * 3 + 2] >>> (L - 64)) & 1;
  if (!kBit) {
    storeCache(cache, line, L, k, fm0, fm1, fm2, em0, em1, em2, loArr, slack, out, false);
    return false;
  }
  // B backward (incremental)
  const bChanged = _bChanged; bChanged.fill(0, 0, k + 1);
  _Bm.fill(0, 0, (k + 1) * 3);
  {
    let lastFil = -1;
    if (fm2) lastFil = 64 + (31 - Math.clz32(fm2));
    else if (fm1) lastFil = 32 + (31 - Math.clz32(fm1));
    else if (fm0) lastFil = 31 - Math.clz32(fm0);
    for (let i = lastFil + 1; i <= L; i++) { if (i < 32) _Bm[k * 3] |= (1 << i); else if (i < 64) _Bm[k * 3 + 1] |= (1 << (i - 32)); else _Bm[k * 3 + 2] |= (1 << (i - 64)); }
  }
  bChanged[k] = haveCache ? ((_Bm[k * 3] !== cache.B[k * 3] || _Bm[k * 3 + 1] !== cache.B[k * 3 + 1] || _Bm[k * 3 + 2] !== cache.B[k * 3 + 2]) ? 1 : 0) : 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], bo = j * 3, no = (j + 1) * 3, po = j * 3;
    if (cacheValidB && !fmChanged && !bChanged[j + 1] && !plChanged[j]) {
      _Bm[bo] = cache.B[bo]; _Bm[bo + 1] = cache.B[bo + 1]; _Bm[bo + 2] = cache.B[bo + 2];
      bChanged[j] = 0;
      continue;
    }
    const sh = len + 1, ws = sh >> 5, bs = sh & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t2 = _Bm[no + 2] >>> bs; t1 = (_Bm[no + 1] >>> bs) | (bs ? _Bm[no + 2] << (32 - bs) : 0); t0 = (_Bm[no] >>> bs) | (bs ? _Bm[no + 1] << (32 - bs) : 0); }
    else if (ws === 1) { t0 = (_Bm[no + 1] >>> bs) | (bs ? _Bm[no + 2] << (32 - bs) : 0); t1 = _Bm[no + 2] >>> bs; }
    else { t0 = _Bm[no + 2] >>> bs; }
    const bL = L < 32 ? (_Bm[no] >>> L) & 1 : L < 64 ? (_Bm[no + 1] >>> (L - 32)) & 1 : (_Bm[no + 2] >>> (L - 64)) & 1;
    if (bL) { const eb = L - len; if (eb < 32) t0 |= (1 << eb); else if (eb < 64) t1 |= (1 << (eb - 32)); else t2 |= (1 << (eb - 64)); }
    _Bm[bo] = (_plAll[po] & t0) >>> 0; _Bm[bo + 1] = (_plAll[po + 1] & t1) >>> 0; _Bm[bo + 2] = (_plAll[po + 2] & t2) >>> 0;
    closureB(bo, L);
    bChanged[j] = haveCache ? ((_Bm[bo] !== cache.B[bo] || _Bm[bo + 1] !== cache.B[bo + 1] || _Bm[bo + 2] !== cache.B[bo + 2]) ? 1 : 0) : 1;
  }
  // cover + canEmpty (incremental per block)
  _cov[0] = _cov[1] = _cov[2] = 0;
  _ce[0] = _ce[1] = _ce[2] = 0;
  if (!haveCache) { cache.smear = new Uint32Array(80 * 3); cache.sepCE = new Uint32Array(80 * 3); cache.skipCE = new Uint32Array(81 * 3); }
  for (let j = 0; j < k; j++) {
    const len = clue[j], fo = j * 3, no = (j + 1) * 3, po = j * 3;
    if (cacheValidB && !fChanged[j] && !bChanged[j + 1] && !plChanged[j]) {
      _cov[0] |= cache.smear[po]; _cov[1] |= cache.smear[po + 1]; _cov[2] |= cache.smear[po + 2];
      _ce[0] |= cache.sepCE[po]; _ce[1] |= cache.sepCE[po + 1]; _ce[2] |= cache.sepCE[po + 2];
      continue;
    }
    const sh = len + 1, ws = sh >> 5, bs = sh & 31;
    let t0 = 0, t1 = 0, t2 = 0;
    if (ws === 0) { t2 = _Bm[no + 2] >>> bs; t1 = (_Bm[no + 1] >>> bs) | (bs ? _Bm[no + 2] << (32 - bs) : 0); t0 = (_Bm[no] >>> bs) | (bs ? _Bm[no + 1] << (32 - bs) : 0); }
    else if (ws === 1) { t0 = (_Bm[no + 1] >>> bs) | (bs ? _Bm[no + 2] << (32 - bs) : 0); t1 = _Bm[no + 2] >>> bs; }
    else { t0 = _Bm[no + 2] >>> bs; }
    const bL = L < 32 ? (_Bm[no] >>> L) & 1 : L < 64 ? (_Bm[no + 1] >>> (L - 32)) & 1 : (_Bm[no + 2] >>> (L - 64)) & 1;
    if (bL) { const eb = L - len; if (eb < 32) t0 |= (1 << eb); else if (eb < 64) t1 |= (1 << (eb - 32)); else t2 |= (1 << (eb - 64)); }
    let v0 = _Fm[fo] & _plAll[po] & t0, v1 = _Fm[fo + 1] & _plAll[po + 1] & t1, v2 = _Fm[fo + 2] & _plAll[po + 2] & t2;
    let e0 = 0, e1 = 0, e2 = 0;
    {
      const ws2 = len >> 5, bs2 = len & 31;
      if (ws2 === 0) { e0 = (v0 << bs2) >>> 0; e1 = ((v1 << bs2) | (bs2 ? v0 >>> (32 - bs2) : 0)) >>> 0; e2 = ((v2 << bs2) | (bs2 ? v1 >>> (32 - bs2) : 0)) >>> 0; }
      else if (ws2 === 1) { e1 = (v0 << bs2) >>> 0; e2 = ((v1 << bs2) | (bs2 ? v0 >>> (32 - bs2) : 0)) >>> 0; }
      else { e2 = (v0 << bs2) >>> 0; }
    }
    cache.sepCE[po] = e0; cache.sepCE[po + 1] = e1; cache.sepCE[po + 2] = e2;
    _ce[0] |= e0; _ce[1] |= e1; _ce[2] |= e2;
    let remaining = len - 1, step = 1;
    let s0 = v0, s1 = v1, s2 = v2;
    while (remaining > 0) {
      const take = Math.min(step, remaining);
      const ws2 = take >> 5, bs2 = take & 31;
      if (ws2 === 0) { s2 |= ((s2 << bs2) | (bs2 ? s1 >>> (32 - bs2) : 0)); s1 |= ((s1 << bs2) | (bs2 ? s0 >>> (32 - bs2) : 0)); s0 |= (s0 << bs2); }
      else if (ws2 === 1) { s2 |= ((s1 << bs2) | (bs2 ? s0 >>> (32 - bs2) : 0)); s1 |= (s0 << bs2); }
      else { s2 |= (s0 << bs2); }
      s0 >>>= 0; s1 >>>= 0; s2 >>>= 0;
      remaining -= take; step *= 2;
    }
    cache.smear[po] = s0; cache.smear[po + 1] = s1; cache.smear[po + 2] = s2;
    _cov[0] |= s0; _cov[1] |= s1; _cov[2] |= s2;
  }
  for (let j = 0; j <= k; j++) {
    const fo = j * 3;
    if (cacheValidB && !fChanged[j] && !bChanged[j]) {
      _ce[0] |= cache.skipCE[fo]; _ce[1] |= cache.skipCE[fo + 1]; _ce[2] |= cache.skipCE[fo + 2];
      continue;
    }
    const t0 = (_Bm[fo] >>> 1) | (_Bm[fo + 1] << 31);
    const t1 = (_Bm[fo + 1] >>> 1) | (_Bm[fo + 2] << 31);
    const t2 = _Bm[fo + 2] >>> 1;
    const c0 = (_Fm[fo] & t0) >>> 0, c1 = (_Fm[fo + 1] & t1) >>> 0, c2 = (_Fm[fo + 2] & t2) >>> 0;
    cache.skipCE[fo] = c0; cache.skipCE[fo + 1] = c1; cache.skipCE[fo + 2] = c2;
    _ce[0] |= c0; _ce[1] |= c1; _ce[2] |= c2;
  }
  _ce[0] = (_ce[0] & ~fm0) >>> 0; _ce[1] = (_ce[1] & ~fm1) >>> 0; _ce[2] = (_ce[2] & ~fm2) >>> 0;
  const maxBit = L - 1;
  if (maxBit < 32) { const m = (maxBit === 31 ? 0xFFFFFFFF : ((1 << (maxBit + 1)) - 1)) >>> 0; _cov[0] &= m; _ce[0] &= m; _cov[1] = _cov[2] = _ce[1] = _ce[2] = 0; }
  else if (maxBit < 64) { const m = (maxBit === 63 ? 0xFFFFFFFF : ((1 << (maxBit - 31)) - 1)) >>> 0; _cov[1] &= m; _ce[1] &= m; _cov[2] = _ce[2] = 0; }
  else { const m = ((1 << (maxBit - 63)) - 1) >>> 0; _cov[2] &= m; _ce[2] &= m; }
  let feasible = true;
  for (let i = 0; i < L; i++) {
    const f = i < 32 ? (_cov[0] >>> i) & 1 : i < 64 ? (_cov[1] >>> (i - 32)) & 1 : (_cov[2] >>> (i - 64)) & 1;
    const e = i < 32 ? (_ce[0] >>> i) & 1 : i < 64 ? (_ce[1] >>> (i - 32)) & 1 : (_ce[2] >>> (i - 64)) & 1;
    if (!f && !e) { feasible = false; break; }
    out[i] = f && e ? UNK : f ? FIL : EMP;
  }
  storeCache(cache, line, L, k, fm0, fm1, fm2, em0, em1, em2, loArr, slack, out, feasible);
  return feasible;
}
function storeCache(cache, line, L, k, fm0, fm1, fm2, em0, em1, em2, loArr, slack, out, feasible) {
  if (!cache.F) {
    cache.F = new Uint32Array(80 * 3); cache.B = new Uint32Array(80 * 3); cache.pl = new Uint32Array(80 * 3);
    cache.buf = new Int8Array(92); cache.out = new Int8Array(92);
    if (!cache.smear) { cache.smear = new Uint32Array(80 * 3); cache.sepCE = new Uint32Array(80 * 3); cache.skipCE = new Uint32Array(81 * 3); }
  }
  cache.k = k; cache.lo = loArr; cache.slack = slack; cache.feasible = feasible;
  cache.fm = [fm0, fm1, fm2]; cache.em = [em0, em1, em2];
  cache.validB = feasible;
  cache.F.set(_Fm.subarray(0, (k + 1) * 3));
  cache.B.set(_Bm.subarray(0, (k + 1) * 3));
  cache.pl.set(_plAll.subarray(0, k * 3));
  cache.buf.set(line.subarray(0, L));
  cache.out.set(out.subarray(0, L));
}
function makeLineCache() { return { k: -1 }; }

const _fmR = new Uint32Array(3), _emR = new Uint32Array(3);
// ---- cached relaxed-backward tables + explanation extraction from live F tables ----
function computeBp(clue, L, target, tc) {
  const k = clue.length;
  _fmR[0] = _fmR[1] = _fmR[2] = 0; _emR[0] = _emR[1] = _emR[2] = 0;
  if (target >= 0) {
    if (tc === FIL) _fmR[target >> 5] |= (1 << (target & 31));
    else _emR[target >> 5] |= (1 << (target & 31));
  }
  buildSkipMasks(_fmR, 0);
  for (let j = 0; j < k; j++) { placeable(_pl, _fmR, _emR, clue[j], L); bsCopy(_plAllR, j * 3, _pl, 0); }
  const Bp = new Uint32Array((k + 1) * 3);
  let lastFil = -1;
  for (let i = L - 1; i >= 0; i--) if (bsGet(_fmR, 0, i)) { lastFil = i; break; }
  for (let i = lastFil + 1; i <= L; i++) bsSet(Bp, k * 3, i);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    bsShr(_tmp, 0, Bp, (j + 1) * 3, len + 1);
    if (bsGet(Bp, (j + 1) * 3, L)) bsSet(_tmp, 0, L - len);
    bsAnd(_vs, 0, _plAllR, j * 3, _tmp, 0);
    bsCopy(Bp, j * 3, _vs, 0);
    skipClosureB(Bp, j * 3);
    maskBits(Bp, j * 3, L);
  }
  return Bp;
}
// Extract explanation using F tables currently in _Fm (from solveLineBS on vals WITHOUT target constraint)
// and _plAll (placeable under vals). Bp from computeBp(clue, L, target, tc).
const _filBits = new Uint32Array(3), _empBits = new Uint32Array(3);
const _vsS = new Uint32Array(3);
function extractExpl(vals, L, clue, target, tc, Bp) {
  const k = clue.length;
  _filBits[0] = _filBits[1] = _filBits[2] = 0;
  _empBits[0] = _empBits[1] = _empBits[2] = 0;
  for (let i = 0; i < L; i++) {
    const v = i === target ? tc : vals[i];
    if (v === FIL) _filBits[i >> 5] |= (1 << (i & 31));
    else if (v === EMP) _empBits[i >> 5] |= (1 << (i & 31));
  }
  const expl = [];
  const inExpl = new Uint8Array(L);
  const addExpl = (i) => { if (i !== target && !inExpl[i]) { inExpl[i] = 1; expl.push(i); } };
  for (let j = 0; j <= k; j++) {
    // skip transitions blocked by FIL cells
    bsShr(_tmp, 0, Bp, j * 3, 1);
    bsAnd(_tmp2, 0, _Fm, j * 3, _tmp, 0);
    for (let w = 0; w < 3; w++) {
      let word = (_tmp2[w] & _filBits[w]) >>> 0;
      while (word) {
        const lsb = word & -word;
        addExpl(w * 32 + (31 - Math.clz32(lsb)));
        word ^= lsb;
      }
    }
    if (j < k) {
      const len = clue[j];
      bsShr(_tmp, 0, Bp, (j + 1) * 3, len + 1);
      if (bsGet(Bp, (j + 1) * 3, L)) bsSet(_tmp, 0, L - len);
      bsAnd(_tmp2, 0, _Fm, j * 3, _tmp, 0);
      // blocked starts = candidates & ~placeable
      for (let w = 0; w < 3; w++) {
        let word = (_tmp2[w] & ~_plAll[j * 3 + w]) >>> 0;
        while (word) {
          const lsb = word & -word;
          const i = w * 32 + (31 - Math.clz32(lsb));
          word ^= lsb;
          if (i + len > L) continue;
          // find blocking cell: first EMP in [i, i+len), else separator FIL
          let blockedBy = -1;
          for (let u = i; u < i + len; u++) if ((_empBits[u >> 5] >>> (u & 31)) & 1) { blockedBy = u; break; }
          if (blockedBy < 0 && i + len < L && ((_filBits[(i + len) >> 5] >>> ((i + len) & 31)) & 1)) blockedBy = i + len;
          if (blockedBy >= 0) addExpl(blockedBy);
        }
      }
    }
  }
  return expl;
}


// Backward relaxed tables under arbitrary masks (filMask/empMask as 3-word arrays at offset 0).
function computeBpMasks(clue, L, fm, em) {
  const k = clue.length;
  buildSkipMasks(fm, 0);
  for (let j = 0; j < k; j++) { placeable(_pl, fm, em, clue[j], L); bsCopy(_plAllR, j * 3, _pl, 0); }
  const Bp = new Uint32Array((k + 1) * 3);
  let lastFil = -1;
  for (let i = L - 1; i >= 0; i--) if (bsGet(fm, 0, i)) { lastFil = i; break; }
  for (let i = lastFil + 1; i <= L; i++) bsSet(Bp, k * 3, i);
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j];
    bsShr(_tmp, 0, Bp, (j + 1) * 3, len + 1);
    if (bsGet(Bp, (j + 1) * 3, L)) bsSet(_tmp, 0, L - len);
    bsAnd(_vs, 0, _plAllR, j * 3, _tmp, 0);
    bsCopy(Bp, j * 3, _vs, 0);
    skipClosureB(Bp, j * 3);
    maskBits(Bp, j * 3, L);
  }
  return Bp;
}
// Explanation for "block jB does not start at s": F tables in _Fm (assignment), BpS under s-assumption.
function extractExplStart(vals, L, clue, BpS) {
  const k = clue.length;
  _filBits[0] = _filBits[1] = _filBits[2] = 0;
  _empBits[0] = _empBits[1] = _empBits[2] = 0;
  for (let i = 0; i < L; i++) {
    if (vals[i] === FIL) _filBits[i >> 5] |= (1 << (i & 31));
    else if (vals[i] === EMP) _empBits[i >> 5] |= (1 << (i & 31));
  }
  const expl = [];
  const inExpl = new Uint8Array(L);
  const addExpl = (i) => { if (!inExpl[i]) { inExpl[i] = 1; expl.push(i); } };
  for (let j = 0; j <= k; j++) {
    bsShr(_tmp, 0, BpS, j * 3, 1);
    bsAnd(_tmp2, 0, _Fm, j * 3, _tmp, 0);
    for (let w = 0; w < 3; w++) {
      let word = (_tmp2[w] & _filBits[w]) >>> 0;
      while (word) { const lsb = word & -word; addExpl(w * 32 + (31 - Math.clz32(lsb))); word ^= lsb; }
    }
    if (j < k) {
      const len = clue[j];
      bsShr(_tmp, 0, BpS, (j + 1) * 3, len + 1);
      if (bsGet(BpS, (j + 1) * 3, L)) bsSet(_tmp, 0, L - len);
      bsAnd(_tmp2, 0, _Fm, j * 3, _tmp, 0);
      for (let w = 0; w < 3; w++) {
        let word = (_tmp2[w] & ~_plAll[j * 3 + w]) >>> 0;
        while (word) {
          const lsb = word & -word;
          const i = w * 32 + (31 - Math.clz32(lsb));
          word ^= lsb;
          if (i + len > L) continue;
          let blockedBy = -1;
          for (let u = i; u < i + len; u++) if ((_empBits[u >> 5] >>> (u & 31)) & 1) { blockedBy = u; break; }
          if (blockedBy < 0 && i + len < L && ((_filBits[(i + len) >> 5] >>> ((i + len) & 31)) & 1)) blockedBy = i + len;
          if (blockedBy >= 0) addExpl(blockedBy);
        }
      }
    }
  }
  return expl;
}

// ---- SAT encoding with marginals ----
function encodeSAT(P) {
  const { W, H, rows, cols } = P;
  let nVars = W * H;
  let flat = new Int32Array(1 << 20); let flatLen = 0;
  let coffs = new Int32Array(1 << 16); let clens = new Int32Array(1 << 16); let nCl = 0;
  const growFlat = (need) => { if (flatLen + need > flat.length) { const nf = new Int32Array(Math.max(flatLen + need, flat.length * 2)); nf.set(flat.subarray(0, flatLen)); flat = nf; } };
  const beginClause = () => {
    if (nCl >= coffs.length) { const a = new Int32Array(coffs.length * 2); a.set(coffs); coffs = a; const b = new Int32Array(clens.length * 2); b.set(clens); clens = b; }
    coffs[nCl] = flatLen;
  };
  const endClause = () => { clens[nCl] = flatLen - coffs[nCl]; nCl++; };
  const emit1 = (a) => { beginClause(); growFlat(1); flat[flatLen++] = a; endClause(); };
  const emit2 = (a, b) => { beginClause(); growFlat(2); flat[flatLen++] = a; flat[flatLen++] = b; endClause(); };
  const cellLit = (x, y, neg) => (y * W + x) * 2 + (neg ? 1 : 0);
  const newVar = () => nVars++;
  const startMarginal = new Map();
  const startPos = new Map();
  const blocks = [];
  const cellAct = new Float64Array(W * H);
  const cellPol = new Int8Array(W * H).fill(1);
  const cellP = new Float64Array(W * H).fill(0.5);
  function lineMarginals(clue, L) {
    const k = clue.length, W2 = L + 2;
    const F = new Float64Array((k + 1) * W2), B = new Float64Array((k + 1) * W2);
    for (let i = 0; i <= L; i++) F[i] = 1;
    for (let j = 1; j <= k; j++) { const len = clue[j - 1]; for (let i = 1; i <= L; i++) { let v = F[j * W2 + i - 1]; const s = i - len; if (s >= 0) v += j === 1 ? F[s] : (s >= 1 ? F[(j - 1) * W2 + s - 1] : 0); F[j * W2 + i] = v; } }
    for (let i = 0; i <= L; i++) B[k * W2 + i] = 1;
    for (let j = k - 1; j >= 0; j--) { const len = clue[j]; for (let i = L - 1; i >= 0; i--) { let v = B[j * W2 + i + 1]; const e = i + len; if (e <= L) v += j === k - 1 ? B[k * W2 + e] : (e < L ? B[(j + 1) * W2 + e + 1] : 0); B[j * W2 + i] = v; } }
    const tot = F[k * W2 + L];
    const cp = new Float64Array(L), sp = [];
    for (let j = 0; j < k; j++) {
      const len = clue[j]; const arr = new Float64Array(L + 1);
      for (let s = 0; s + len <= L; s++) {
        const left = j === 0 ? F[s] : (s >= 1 ? F[j * W2 + s - 1] : 0);
        const e = s + len;
        const right = j === k - 1 ? B[k * W2 + e] : (e < L ? B[(j + 1) * W2 + e + 1] : 0);
        const w = tot > 0 ? left * right / tot : 0;
        arr[s] = w;
        for (let t = s; t < e; t++) cp[t] += w;
      }
      sp.push(arr);
    }
    return { cp, sp };
  }
  function encodeLine(clue, L, getCell, getCellIdx) {
    const k = clue.length;
    const { cp, sp } = lineMarginals(clue, L);
    for (let i = 0; i < L; i++) cellP[getCellIdx(i)] += (cp[i] - 0.5) * 0.5;
    if (k === 0) { for (let i = 0; i < L; i++) emit1(getCell(i, true)); return; }
    const total = clue.reduce((a, b) => a + b, 0);
    const slack = L - total - (k - 1);
    const lo = []; let acc = 0;
    for (let j = 0; j < k; j++) { lo.push(acc); acc += clue[j] + 1; }
    const starts = [];
    for (let j = 0; j < k; j++) {
      const arr = [];
      for (let s = lo[j]; s <= lo[j] + slack; s++) { const v = newVar(); arr.push(v); startMarginal.set(v, sp[j][s]); startPos.set(v, s); }
      starts.push(arr);
      blocks.push({ vars: arr.slice() });
      beginClause(); growFlat(arr.length); for (let q = 0; q < arr.length; q++) flat[flatLen++] = arr[q] * 2; endClause();
      for (let a = 0; a < arr.length; a++) for (let b = a + 1; b < arr.length; b++) emit2(arr[a] * 2 + 1, arr[b] * 2 + 1);
      for (let si = 0; si < arr.length; si++) {
        const s = lo[j] + si, v = arr[si];
        for (let t = s; t < s + clue[j]; t++) emit2(v * 2 + 1, getCell(t, false));
        if (s > 0) emit2(v * 2 + 1, getCell(s - 1, true));
        if (s + clue[j] < L) emit2(v * 2 + 1, getCell(s + clue[j], true));
      }
      if (j > 0) {
        const prev = starts[j - 1], plen = clue[j - 1];
        for (let si = 0; si < arr.length; si++) {
          const s = lo[j] + si;
          for (let pi = 0; pi < prev.length; pi++) {
            const ps = lo[j - 1] + pi;
            if (ps + plen + 1 > s) emit2(arr[si] * 2 + 1, prev[pi] * 2 + 1);
          }
        }
      }
    }
    for (let i = 0; i < L; i++) {
      beginClause(); growFlat(64);
      flat[flatLen++] = getCell(i, true);
      for (let j = 0; j < k; j++) for (let si = 0; si < starts[j].length; si++) {
        const s = lo[j] + si;
        if (s <= i && i < s + clue[j]) { growFlat(1); flat[flatLen++] = starts[j][si] * 2; }
      }
      endClause();
    }
  }
  for (let y = 0; y < H; y++) encodeLine(rows[y], W, (i, neg) => cellLit(i, y, neg), (i) => y * W + i);
  const rowStartEnd = nVars;
  for (let x = 0; x < W; x++) encodeLine(cols[x], H, (i, neg) => cellLit(x, i, neg), (i) => i * W + x);
  for (let i = 0; i < W * H; i++) { const p = Math.min(0.999, Math.max(0.001, cellP[i])); cellPol[i] = p >= 0.5 ? 1 : -1; cellAct[i] = Math.abs(p - 0.5); }
  return { nVars, flat: flat.subarray(0, flatLen), coffs: coffs.subarray(0, nCl), clens: clens.subarray(0, nCl), rowStartEnd, startMarginal, cellAct, cellPol, blocks, startPos };
}

// ---- CDCL + line theory propagation ----
class Solver2 {
  constructor(P, enc, opts = {}) {
    this.P = P; this.W = P.W; this.H = P.H;
    this.n = enc.nVars;
    this.nCells = P.W * P.H;
    this.assign = new Int8Array(this.n);
    this.level = new Int32Array(this.n);
    this.trailPos = new Int32Array(this.n).fill(-1);
    this.reasonKind = new Uint8Array(this.n); // 0 decision/none, 1 clause, 2 line
    this.reasonId = new Int32Array(this.n).fill(-1);
    this.activity = new Float64Array(this.n);
    this.polarity = new Int8Array(this.n).fill(1);
    this.trail = new Int32Array(this.n);
    this.trailLen = 0;
    this.trailLim = [];
    this.qhead = 0;
    this.varInc = 1;
    this.decay = opts.decay || 0.95;
    this.conflicts = 0; this.props = 0; this.lineSolves = 0; this.decisions = 0; this.lineConflicts = 0;
    this.cData = new Int32Array(1 << 21); this.cDataLen = 0;
    this.cOff = new Int32Array(1 << 16); this.cLen = new Int32Array(1 << 16);
    this.cLbd = new Int32Array(1 << 16); this.cDel = new Uint8Array(1 << 16); this.cLearnt = new Uint8Array(1 << 16);
    this.nClauses = 0;
    this.wPool = new Int32Array(1 << 20); this.wPoolLen = 0;
    this.wStart = new Int32Array(this.n * 2); this.wLen = new Int32Array(this.n * 2); this.wCap = new Int32Array(this.n * 2);
    this.nOrigClauses = 0;
    this.learnts = [];
    this.maxLearnts = opts.maxLearnts0 || 4000;
    this.seen = new Uint8Array(this.n);
    this._minVisited = new Int32Array(this.n); this._minStamp = 0;
    this._learntBuf = [0]; this._minOutBuf = [0];
    this.heap = new Int32Array(1024); this.heapLen = 0;
    this.heapPos = new Int32Array(this.n).fill(-1);
    this.heapGen = new Int32Array(this.n);
    this.ok = true;
    this.branchLo = this.nCells;
    this.branchHi = enc.nVars;
    this.useLine = opts.line !== false;
    this.lineThresh = opts.lineThresh ?? 2;
    this.restartMode = opts.restart || 'glucose';
    this.optsMinimize = opts.minimize;
    this._gq = []; this._gsum = 0; this._gcnt = 0;
    this._rc = 0; this._li = 0;
    this.bestTrail = 0;
    this._valsScratch = new Int8Array(90);
    this.lineExpl = new Array(this.nCells).fill(null);
    this.startExpl = new Array(this.n).fill(null);
    this.explLits = new Array(this.n).fill(null);
    this.derivSeq = new Int32Array(this.n).fill(-1);
    this.derivTarget = new Int32Array(this.n).fill(-1); // cell idx in line, or start pos
    this.derivKind2 = new Uint8Array(this.n); // 1 = cell derivation, 2 = start derivation
    this.solveSeq = 0;
    this.snapRing = [];
    for (let i = 0; i < this.H + this.W; i++) {
      const slots = [];
      for (let s2 = 0; s2 < 16; s2++) slots.push({ seq: -1, F: new Uint32Array(80 * 3), pl: new Uint32Array(80 * 3), buf: new Int8Array(92), k: 0 });
      this.snapRing.push(slots);
    }
    this.bpSCache = new Map();
    this.startPosArr = new Int32Array(this.n).fill(-1);
    for (const [v, s] of enc.startPos) this.startPosArr[v] = s;
    this.lineBlocks = [];
    {
      let bi2 = 0;
      for (let y = 0; y < P.H; y++) { const arr = []; for (let j = 0; j < P.rows[y].length; j++) arr.push(bi2++); this.lineBlocks.push(arr); }
      for (let x = 0; x < P.W; x++) { const arr = []; for (let j = 0; j < P.cols[x].length; j++) arr.push(bi2++); this.lineBlocks.push(arr); }
    }
    this.startDerivs = 0;
    this._invStarts = new Int32Array(512);
    this.hashR = new Uint32Array(this.H); this.hashC = new Uint32Array(this.W);
    this.lastHashR = new Uint32Array(this.H).fill(0xFFFFFFFF);
    this.lastHashC = new Uint32Array(this.W).fill(0xFFFFFFFF);
    this.hashSkips = 0;
    this.useTarget = opts.target !== false;
    this.optsDiag = opts.diag; this.bestSnap = null;
    this.confExplCells = null; this.confLineId = -1;
    this.bpCache = new Map();
    this.derivations = 0;
    // line state
    this.pendR = new Int32Array(this.H);
    this.pendC = new Int32Array(this.W);
    this.lastDerivR = new Int32Array(this.H); this.lastDerivC = new Int32Array(this.W);
    this.unkR = new Int32Array(this.H).fill(this.W);
    this.unkC = new Int32Array(this.W).fill(this.H);
    this.lazyLine = opts.lazyLine || 0;
    this.probeEnabled = opts.probe || false;
    this.probeInterval = opts.probeInterval || 3000;
    this.probeMaxCand = opts.probeMaxCand || 6;
    this.probeBudget = opts.probeBudget || 150;
    this.lastProbeConf = -1000000;
    this.probes = 0; this.probeFailed = 0;
    this.probeEnabled = opts.probe || false;
    this.probeInterval = opts.probeInterval || 3000;
    this.probeMaxCand = opts.probeMaxCand || 6;
    this.probeBudget = opts.probeBudget || 150;
    this.lastProbeConf = -1000000;
    this.probes = 0; this.probeFailed = 0;
    this.lineCaches = [];
    for (let i = 0; i < this.H + this.W; i++) this.lineCaches.push(makeLineCache());
    this.rowBuf = new Int8Array(this.W); this.rowOut = new Int8Array(this.W);
    this.colBuf = new Int8Array(this.H); this.colOut = new Int8Array(this.H);
    // initial activity/polarity
    for (let i = 0; i < this.nCells; i++) { this.activity[i] = enc.cellAct[i]; this.polarity[i] = enc.cellPol[i]; }
    // modal start polarity per block: find max marginal per (line,block) group — approximate: polarity true if p>=0.5 else false; then fix: exactly the max-p start of each block true.
    // We stored startMarginal per var; group info lost — use p>=0.35 threshold true as approximation? Better: rebuild groups not available; use: polarity = p > 0.5 ? 1 : -1, activity = |logit|*0.5 capped.
    for (const [v, p] of enc.startMarginal) {
      const pc = Math.min(0.999, Math.max(0.001, p));
      this.activity[v] = pc * 2 + 0.01;
      this.polarity[v] = 1;
    }
    this.blocks = enc.blocks;
    this.vsCache = [];
    for (let i = 0; i < this.H + this.W; i++) this.vsCache.push({ words: new Uint32Array(80 * 3), ver: -1, n: 0, list: new Int32Array(512) });
    this.lineStartVer = new Int32Array(this.H + this.W);
    this.blockLine = new Int32Array(this.blocks.length);
    for (let li = 0; li < this.lineBlocks.length; li++) for (const b of this.lineBlocks[li]) this.blockLine[b] = li;

    this.startBlock = new Int32Array(this.n).fill(-1);
    this.blockCand = new Int32Array(this.blocks.length);
    this.blockPlaced = new Uint8Array(this.blocks.length);
    for (let b = 0; b < this.blocks.length; b++) {
      this.blockCand[b] = this.blocks[b].vars.length;
      for (const v of this.blocks[b].vars) this.startBlock[v] = b;
    }

    for (let ci2 = 0; ci2 < enc.clens.length; ci2++) {
      const o2 = enc.coffs[ci2], l2 = enc.clens[ci2];
      this.addClauseFlat(enc.flat, o2, l2);
    }
    this.nOrigClauses = this.nClauses;
    for (let v = this.branchLo; v < this.branchHi; v++) if (this.assign[v] === 0) this.heapInsert(v);
    if (this.useLine) { this.pendR.fill(1); this.pendC.fill(1); }
  }
  heapInsert(v) {
    if (this.heapGen[v] >= 32767) this.heapCompactWrap(v);
    this.heapGen[v]++;
    if (this.heapLen >= this.heap.length) {
      const nh = new Int32Array(this.heap.length + (this.heap.length >> 3) + 16); nh.set(this.heap); this.heap = nh;
    }
    this.heapPos[v] = this.heapLen;
    this.heap[this.heapLen] = (this.heapGen[v] << 16) | v;
    this.heapLen++;
    this.heapUp(this.heapLen - 1);
  }
  heapCompactWrap(v) {
    // generation wrap for var v: drop its entries, heapify (expected never)
    let w = 0;
    for (let i = 0; i < this.heapLen; i++) {
      const e = this.heap[i];
      if ((e & 65535) === v) continue;
      this.heap[w] = e; this.heapPos[e & 65535] = w; w++;
    }
    this.heapLen = w;
    this.heapGen[v] = 0; this.heapPos[v] = -1;
    for (let i = (w >> 1) - 1; i >= 0; i--) this.heapDown(i);
  }
  heapUp(i) { const h = this.heap; while (i > 0) { const p = (i - 1) >> 1; if (this.activity[h[i] & 65535] > this.activity[h[p] & 65535]) { const t = h[i]; h[i] = h[p]; h[p] = t; this.heapPos[h[i] & 65535] = i; this.heapPos[h[p] & 65535] = p; i = p; } else break; } }
  heapDown(i) { const h = this.heap, n = this.heapLen; for (;;) { let l = 2 * i + 1, r = l + 1, m = i; if (l < n && this.activity[h[l] & 65535] > this.activity[h[m] & 65535]) m = l; if (r < n && this.activity[h[r] & 65535] > this.activity[h[m] & 65535]) m = r; if (m === i) break; const t = h[i]; h[i] = h[m]; h[m] = t; this.heapPos[h[i] & 65535] = i; this.heapPos[h[m] & 65535] = m; i = m; } }
  heapPopMax() {
    const h = this.heap;
    while (this.heapLen > 0) {
      const e = h[0];
      const v = e & 65535;
      this.heapLen--;
      if (this.heapLen > 0) { h[0] = h[this.heapLen]; this.heapPos[h[0] & 65535] = 0; this.heapDown(0); }
      if ((e >>> 16) === this.heapGen[v] && this.assign[v] === 0) { this.heapPos[v] = -1; return v; }
    }
    return -1;
  }
  wPush(lit, a0, blocker) {
    if (this.wLen[lit] >= this.wCap[lit]) {
      const newCap = this.wCap[lit] ? this.wCap[lit] * 2 : 4;
      if (this.wPoolLen + newCap > this.wPool.length) {
        const np = new Int32Array(Math.max(this.wPoolLen + newCap, this.wPool.length * 2));
        np.set(this.wPool.subarray(0, this.wPoolLen)); this.wPool = np;
      }
      const ns = this.wPoolLen;
      const os = this.wStart[lit], ol = this.wLen[lit];
      for (let k = 0; k < ol; k++) this.wPool[ns + k] = this.wPool[os + k];
      this.wStart[lit] = ns; this.wCap[lit] = newCap;
      this.wPoolLen += newCap;
    }
    const p = this.wStart[lit] + this.wLen[lit];
    this.wPool[p] = a0; this.wPool[p + 1] = blocker;
    this.wLen[lit] += 2;
  }
  addClause(lits, learnt, lbd) {
    const n = lits.length;
    const ci = this.nClauses;
    if (ci >= this.cOff.length) {
      const g = (a, T) => { const na = new T(a.length * 2); na.set(a); return na; };
      this.cOff = g(this.cOff, Int32Array); this.cLen = g(this.cLen, Int32Array);
      this.cLbd = g(this.cLbd, Int32Array); this.cDel = g(this.cDel, Uint8Array); this.cLearnt = g(this.cLearnt, Uint8Array);
    }
    if (this.cDataLen + n > this.cData.length) {
      const nd = new Int32Array(Math.max(this.cDataLen + n, this.cData.length * 2));
      nd.set(this.cData.subarray(0, this.cDataLen)); this.cData = nd;
    }
    this.cOff[ci] = this.cDataLen; this.cLen[ci] = n; this.cLbd[ci] = lbd || 0;
    this.cDel[ci] = 0; this.cLearnt[ci] = learnt ? 1 : 0;
    for (let k = 0; k < n; k++) this.cData[this.cDataLen++] = lits[k];
    this.nClauses++;
    if (n === 1) {
      if (!this.enqueue(lits[0], 1, ci)) this.ok = false;
    } else if (n === 2) {
      this.wPush(lits[0] ^ 1, (lits[1] << 1) | 1, ci);
      this.wPush(lits[1] ^ 1, (lits[0] << 1) | 1, ci);
    } else {
      this.wPush(lits[0] ^ 1, ci << 1, lits[1]);
      this.wPush(lits[1] ^ 1, ci << 1, lits[0]);
    }
    if (learnt) this.learnts.push(ci);
    return ci;
  }
  addClauseFlat(flat, foff, n) {
    const ci = this.nClauses;
    if (ci >= this.cOff.length) {
      const g = (a, T) => { const na = new T(a.length * 2); na.set(a); return na; };
      this.cOff = g(this.cOff, Int32Array); this.cLen = g(this.cLen, Int32Array);
      this.cLbd = g(this.cLbd, Int32Array); this.cDel = g(this.cDel, Uint8Array); this.cLearnt = g(this.cLearnt, Uint8Array);
    }
    if (this.cDataLen + n > this.cData.length) {
      const nd = new Int32Array(Math.max(this.cDataLen + n, this.cData.length * 2));
      nd.set(this.cData.subarray(0, this.cDataLen)); this.cData = nd;
    }
    this.cOff[ci] = this.cDataLen; this.cLen[ci] = n; this.cLbd[ci] = 0;
    this.cDel[ci] = 0; this.cLearnt[ci] = 0;
    for (let k = 0; k < n; k++) this.cData[this.cDataLen++] = flat[foff + k];
    this.nClauses++;
    if (n === 1) {
      if (!this.enqueue(flat[foff], 1, ci)) this.ok = false;
    } else if (n === 2) {
      this.wPush(flat[foff] ^ 1, (flat[foff + 1] << 1) | 1, ci);
      this.wPush(flat[foff + 1] ^ 1, (flat[foff] << 1) | 1, ci);
    } else {
      this.wPush(flat[foff] ^ 1, ci << 1, flat[foff + 1]);
      this.wPush(flat[foff + 1] ^ 1, ci << 1, flat[foff]);
    }
    return ci;
  }
  enqueue(lit, kind, rid) {
    const v = lit >> 1, a = this.assign[v];
    const want = (lit & 1) ? -1 : 1;
    if (a !== 0) return a === want;
    this.assign[v] = want;
    this.level[v] = this.trailLim.length;
    this.trailPos[v] = this.trailLen;
    this.trail[this.trailLen++] = lit;
    this.reasonKind[v] = kind; this.reasonId[v] = rid;
    this.heapGen[v]++; this.heapPos[v] = -1;
    if (v >= this.nCells) {
      const b = this.startBlock[v];
      if (b >= 0) { this.blockCand[b]--; if (want === 1) this.blockPlaced[b] = 1; this.lineStartVer[this.blockLine[b]]++; }
    }
    if (v < this.nCells) {
      const yy = (v / this.W) | 0, xx = v % this.W;
      this.pendR[yy]++; this.pendC[xx]++;
      this.unkR[yy]--; this.unkC[xx]--;
      const wv = want === 1 ? 0x9E3779B1 : 0x85EBCA6B;
      this.hashR[yy] = (this.hashR[yy] + Math.imul(xx + 1, wv)) >>> 0;
      this.hashC[xx] = (this.hashC[xx] + Math.imul(yy + 1, wv)) >>> 0;
    }
    return true;
  }
  propagateWatchers() {
    const assign = this.assign, data = this.cData, offs = this.cOff, lens = this.cLen, del = this.cDel;
    while (this.qhead < this.trailLen) {
      const p = this.trail[this.qhead++];
      this.props++;
      const base = this.wStart[p];
      let ws = this.wPool;
      const wlen = this.wLen[p];
      let i = 0, j = 0;
      while (i < wlen) {
        const a0 = ws[base + i], blocker = ws[base + i + 1];
        if (a0 & 1) {
          const ci = blocker;
          i += 2;
          if (del[ci]) continue;
          ws[base + j] = a0; ws[base + j + 1] = blocker; j += 2;
          const other = a0 >> 1;
          const oa = assign[other >> 1];
          if (oa !== 0) {
            if ((oa === 1) === ((other & 1) === 0)) continue;
            while (i < wlen) { ws[base + j] = ws[base + i]; ws[base + j + 1] = ws[base + i + 1]; j += 2; i += 2; }
            this.wLen[p] = j;
            return ci;
          }
          if (!this.enqueue(other, 1, ci)) {
            while (i < wlen) { ws[base + j] = ws[base + i]; ws[base + j + 1] = ws[base + i + 1]; j += 2; i += 2; }
            this.wLen[p] = j;
            return ci;
          }
          continue;
        }
        const ci = a0 >> 1;
        if (del[ci]) { i += 2; continue; }
        const ba = assign[blocker >> 1];
        if (ba !== 0 && ((ba === 1) === ((blocker & 1) === 0))) { ws[base + j] = a0; ws[base + j + 1] = blocker; j += 2; i += 2; continue; }
        const off = offs[ci], len = lens[ci];
        if (data[off] === (p ^ 1)) { data[off] = data[off + 1]; data[off + 1] = p ^ 1; }
        i += 2;
        const first = data[off];
        const fa = assign[first >> 1];
        if (fa !== 0 && ((fa === 1) === ((first & 1) === 0))) { ws[base + j] = a0; ws[base + j + 1] = first; j += 2; continue; }
        let found = false;
        for (let k = 2; k < len; k++) {
          const lk = data[off + k]; const la = assign[lk >> 1];
          if (la === 0 || ((la === 1) === ((lk & 1) === 0))) {
            data[off + 1] = lk; data[off + k] = p ^ 1;
            this.wPush(lk ^ 1, ci << 1, first); ws = this.wPool;
            found = true; break;
          }
        }
        if (found) continue;
        ws[base + j] = a0; ws[base + j + 1] = first; j += 2;
        if (fa !== 0) {
          while (i < wlen) { ws[base + j] = ws[base + i]; ws[base + j + 1] = ws[base + i + 1]; j += 2; i += 2; }
          this.wLen[p] = j;
          return ci;
        }
        if (!this.enqueue(first, 1, ci)) {
          while (i < wlen) { ws[base + j] = ws[base + i]; ws[base + j + 1] = ws[base + i + 1]; j += 2; i += 2; }
          this.wLen[p] = j;
          return ci;
        }
      }
      this.wLen[p] = j;
    }
    return -1;
  }
  snapshotLine(lineId, clue, L, buf) {
    const seq = this.solveSeq++;
    const slot = this.snapRing[lineId][seq % 16];
    slot.seq = seq;
    slot.k = clue.length;
    slot.F.set(_Fm.subarray(0, (clue.length + 1) * 3));
    slot.pl.set(_plAll.subarray(0, clue.length * 3));
    slot.buf.set(buf.subarray(0, L));
    return seq;
  }
  getBpS(lineId, clue, L, jB, s) {
    const key = (lineId * 32 + jB) * 128 + s;
    let bp = this.bpSCache.get(key);
    if (bp) return bp;
    if (this.bpSCache.size > 2000) this.bpSCache.clear();
    const len = clue[jB];
    const fm = new Uint32Array(3), em = new Uint32Array(3);
    for (let u = s; u < s + len; u++) fm[u >> 5] |= (1 << (u & 31));
    if (s > 0) em[(s - 1) >> 5] |= (1 << ((s - 1) & 31));
    if (s + len < L) em[(s + len) >> 5] |= (1 << ((s + len) & 31));
    bp = computeBpMasks(clue, L, fm, em);
    this.bpSCache.set(key, bp);
    return bp;
  }
  collectInvalidStarts(lineId, clue, L) {
    const k = clue.length;
    const lbs = this.lineBlocks[lineId];
    const vc = this.vsCache[lineId];
    let same = vc.ver === this.lineStartVer[lineId];
    for (let j = 0; j < k; j++) {
      const len = clue[j];
      bsShr(_tmp, 0, _Bm, (j + 1) * 3, len + 1);
      if (bsGet(_Bm, (j + 1) * 3, L)) bsSet(_tmp, 0, L - len);
      bsAnd(_vsS, 0, _Fm, j * 3, _plAll, j * 3);
      bsAnd(_vsS, 0, _vsS, 0, _tmp, 0);
      if (vc.words[j * 3] !== _vsS[0] || vc.words[j * 3 + 1] !== _vsS[1] || vc.words[j * 3 + 2] !== _vsS[2]) same = false;
      vc.words[j * 3] = _vsS[0]; vc.words[j * 3 + 1] = _vsS[1]; vc.words[j * 3 + 2] = _vsS[2];
    }
    if (same) {
      for (let t = 0; t < vc.n; t++) this._invStarts[t] = vc.list[t];
      return vc.n;
    }
    let n = 0;
    for (let j = 0; j < k; j++) {
      const blk = this.blocks[lbs[j]];
      for (const v of blk.vars) {
        if (this.assign[v] !== 0) continue;
        const s = this.startPosArr[v];
        if (bsGet(vc.words, j * 3, s)) continue;
        this._invStarts[n++] = v;
      }
    }
    vc.ver = this.lineStartVer[lineId];
    vc.n = n;
    for (let t = 0; t < n; t++) vc.list[t] = this._invStarts[t];
    return n;
  }
  getBp(lineId, clue, L, target, tc) {
    const key = lineId * 512 + (target + 1) * 2 + (tc === FIL ? 1 : 0);
    let bp = this.bpCache.get(key);
    if (!bp) {
      if (this.bpCache.size > 2000) this.bpCache.clear();
      bp = computeBp(clue, L, target, tc); this.bpCache.set(key, bp);
    }
    return bp;
  }
  propagateLines(thresh) {
    const { W, H, rows, cols } = this.P;
    let anyDerived = false;
    for (let y = 0; y < H; y++) {
      const thY = this.lazyLine && this.unkR[y] > 24 ? Math.max(thresh, 4) : thresh;
      if (this.pendR[y] < thY) continue;
      if (this.hashR[y] === this.lastHashR[y]) { this.pendR[y] = 0; this.hashSkips++; continue; }
      const off = y * W;
      for (let x = 0; x < W; x++) { const v = this.assign[off + x]; this.rowBuf[x] = v === 1 ? FIL : v === -1 ? EMP : UNK; }
      this.lineSolves++;
      if (!solveLineCached(this.rowBuf, W, rows[y], this.rowOut, this.lineCaches[y])) {
        this.pendR[y] = 0;
        const bp = this.getBp(y, rows[y], W, -1, 0);
        this.confExplCells = extractExpl(this.rowBuf, W, rows[y], -1, 0, bp).map(i => off + i);
        this.confLineId = y;
        return y;
      }
      let nCell = 0, nInv = 0;
      {
        for (let x = 0; x < W; x++) if (this.assign[off + x] === 0 && this.rowOut[x] !== UNK) nCell++;
        nInv = this.collectInvalidStarts(y, rows[y], W);
        if (nCell > 0 || nInv > 0) {
          const seq = this.snapshotLine(y, rows[y], W, this.rowBuf);
          for (let x = 0; x < W; x++) {
            if (this.assign[off + x] === 0 && this.rowOut[x] !== UNK) {
              const cell = off + x;
              this.derivSeq[cell] = seq; this.derivTarget[cell] = x; this.derivKind2[cell] = 1;
              this.derivations++;
              this.enqueue(cell * 2 + (this.rowOut[x] === FIL ? 0 : 1), 2, y);
              anyDerived = true;
            }
          }
          for (let t = 0; t < nInv; t++) {
            const v = this._invStarts[t];
            this.derivSeq[v] = seq; this.derivTarget[v] = this.startPosArr[v]; this.derivKind2[v] = 2;
            this.startDerivs++;
            this.enqueue(v * 2 + 1, 2, y);
            anyDerived = true;
          }
        }
      }
      this.lastDerivR[y] = nCell + nInv;
      this.pendR[y] = 0;
      this.lastHashR[y] = this.hashR[y];
    }
    for (let x = 0; x < W; x++) {
      const thX = this.lazyLine && this.unkC[x] > 24 ? Math.max(thresh, 4) : thresh;
      if (this.pendC[x] < thX) continue;
      if (this.hashC[x] === this.lastHashC[x]) { this.pendC[x] = 0; this.hashSkips++; continue; }
      for (let y = 0; y < H; y++) { const v = this.assign[y * W + x]; this.colBuf[y] = v === 1 ? FIL : v === -1 ? EMP : UNK; }
      this.lineSolves++;
      if (!solveLineCached(this.colBuf, H, cols[x], this.colOut, this.lineCaches[H + x])) {
        this.pendC[x] = 0;
        const bp = this.getBp(H + x, cols[x], H, -1, 0);
        this.confExplCells = extractExpl(this.colBuf, H, cols[x], -1, 0, bp).map(i => i * W + x);
        this.confLineId = H + x;
        return H + x;
      }
      let nCell = 0, nInv = 0;
      {
        for (let y = 0; y < H; y++) if (this.assign[y * W + x] === 0 && this.colOut[y] !== UNK) nCell++;
        nInv = this.collectInvalidStarts(H + x, cols[x], H);
        if (nCell > 0 || nInv > 0) {
          const seq = this.snapshotLine(H + x, cols[x], H, this.colBuf);
          for (let y = 0; y < H; y++) {
            if (this.assign[y * W + x] === 0 && this.colOut[y] !== UNK) {
              const cell = y * W + x;
              this.derivSeq[cell] = seq; this.derivTarget[cell] = y; this.derivKind2[cell] = 1;
              this.derivations++;
              this.enqueue(cell * 2 + (this.colOut[y] === FIL ? 0 : 1), 2, H + x);
              anyDerived = true;
            }
          }
          for (let t = 0; t < nInv; t++) {
            const v = this._invStarts[t];
            this.derivSeq[v] = seq; this.derivTarget[v] = this.startPosArr[v]; this.derivKind2[v] = 2;
            this.startDerivs++;
            this.enqueue(v * 2 + 1, 2, H + x);
            anyDerived = true;
          }
        }
      }
      this.lastDerivC[x] = nCell + nInv;
      this.pendC[x] = 0;
      this.lastHashC[x] = this.hashC[x];
    }
    return anyDerived ? -2 : -1;
  }
  propagate() {
    for (;;) {
      const cw = this.propagateWatchers();
      if (cw >= 0) return { kind: 'clause', id: cw };
      if (!this.useLine) return null;
      let cl = this.propagateLines(this.lineThresh);
      if (cl >= 0) return { kind: 'line', id: cl };
      if (cl === -2) continue;
      cl = this.propagateLines(1);
      if (cl >= 0) return { kind: 'line', id: cl };
      if (cl === -2) continue;
      if (this.qhead >= this.trailLen) return null;
    }
  }
  reasonLits(p, cache) {
    const v = p >> 1;
    const hit = cache.get(v);
    if (hit) return hit;
    let lits;
    if (this.reasonKind[v] === 1) {
      const ci = this.reasonId[v], off = this.cOff[ci], len = this.cLen[ci];
      lits = [];
      for (let k = 0; k < len; k++) lits.push(this.cData[off + k]);
    } else {
      lits = this.explLits[v];
      if (!lits) {
        lits = this.extractReason(v, p);
        this.explLits[v] = lits;
      }
    }
    cache.set(v, lits);
    return lits;
  }
  extractReason(v, p) {
    const lineId = this.reasonId[v];
    const { W, H, rows, cols } = this.P;
    const isRow = lineId < H;
    const L = isRow ? W : H;
    const clue = isRow ? rows[lineId] : cols[lineId - H];
    const cellOf = isRow ? (i) => lineId * W + i : (i) => i * W + (lineId - H);
    const seq = this.derivSeq[v];
    const slot = this.snapRing[lineId][seq % 16];
    let explCells;
    if (slot.seq === seq) {
      // load snapshot tables
      _Fm.set(slot.F.subarray(0, (clue.length + 1) * 3));
      _plAll.set(slot.pl.subarray(0, clue.length * 3));
      const buf = slot.buf;
      if (this.derivKind2[v] === 1) {
        const target = this.derivTarget[v];
        const forcedVal = this.assign[v] === 1 ? FIL : EMP;
        const bp = this.getBp(lineId, clue, L, target, forcedVal === FIL ? EMP : FIL);
        explCells = extractExpl(buf, L, clue, target, forcedVal === FIL ? EMP : FIL, bp);
      } else {
        // find block index for this start var
        const lbs = this.lineBlocks[lineId];
        let jB = -1;
        for (let j = 0; j < lbs.length; j++) if (this.blocks[lbs[j]].vars.includes(v)) { jB = j; break; }
        const bpS = this.getBpS(lineId, clue, L, jB, this.derivTarget[v]);
        explCells = extractExplStart(buf, L, clue, bpS);
      }
    } else {
      // fallback: reconstruct vals from trail positions and recompute
      const vals = this._valsScratch;
      const myPos = this.trailPos[v];
      for (let i = 0; i < L; i++) {
        const cell = cellOf(i);
        if (cell === v) { vals[i] = UNK; continue; }
        vals[i] = (this.assign[cell] !== 0 && this.trailPos[cell] < myPos) ? (this.assign[cell] === 1 ? FIL : EMP) : UNK;
      }
      const outTmp = isRow ? this.rowOut : this.colOut;
      solveLineCached(vals, L, clue, outTmp, this.lineCaches[lineId]);
      if (this.derivKind2[v] === 1) {
        const target = this.derivTarget[v];
        const forcedVal = this.assign[v] === 1 ? FIL : EMP;
        const bp = this.getBp(lineId, clue, L, target, forcedVal === FIL ? EMP : FIL);
        explCells = extractExpl(vals, L, clue, target, forcedVal === FIL ? EMP : FIL, bp);
      } else {
        const lbs = this.lineBlocks[lineId];
        let jB = -1;
        for (let j = 0; j < lbs.length; j++) if (this.blocks[lbs[j]].vars.includes(v)) { jB = j; break; }
        const bpS = this.getBpS(lineId, clue, L, jB, this.derivTarget[v]);
        explCells = extractExplStart(vals, L, clue, bpS);
      }
    }
    const lits = [p];
    for (let k = 0; k < explCells.length; k++) {
      const cell = cellOf(explCells[k]);
      lits.push(cell * 2 + (this.assign[cell] === 1 ? 1 : 0));
    }
    return lits;
  }
  conflictLits(conf, cache) {
    if (conf.kind === 'clause') {
      const ci = conf.id, off = this.cOff[ci], len = this.cLen[ci];
      const lits = [];
      for (let k = 0; k < len; k++) lits.push(this.cData[off + k]);
      return lits;
    }
    const lits = [];
    const expl = this.confExplCells;
    for (let k = 0; k < expl.length; k++) {
      const cell = expl[k];
      lits.push(cell * 2 + (this.assign[cell] === 1 ? 1 : 0));
    }
    return lits;
  }
  bump(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) { for (let i = 0; i < this.n; i++) this.activity[i] *= 1e-100; this.varInc *= 1e-100; }
    if (this.heapPos[v] >= 0 && (this.heap[this.heapPos[v]] >>> 16) === this.heapGen[v]) this.heapUp(this.heapPos[v]);
  }
  analyze(conf) {
    const cache = new Map();
    const learnt = this._learntBuf; learnt.length = 1; learnt[0] = 0;
    const seen = this.seen;
    let pathC = 0, p = -1;
    let idx = this.trailLen - 1;
    const curLevel = this.trailLim.length;
    let lits = this.conflictLits(conf, cache);
    do {
      for (let k = 0; k < lits.length; k++) {
        const lit = lits[k]; if (lit === p) continue; const v = lit >> 1;
        if (!seen[v] && this.level[v] > 0) {
          this.bump(v);
          seen[v] = 1;
          if (this.level[v] >= curLevel) pathC++;
          else learnt.push(lit);
        }
      }
      while (!seen[this.trail[idx] >> 1]) idx--;
      p = this.trail[idx--];
      seen[p >> 1] = 0;
      pathC--;
      if (pathC > 0) lits = this.reasonLits(p, cache);
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    const min = (this.optsMinimize === false || learnt.length > 60) ? learnt : this.minimize(learnt, cache);
    let btLevel = 0;
    const lvlSeen = new Set();
    for (let k = 1; k < min.length; k++) {
      seen[min[k] >> 1] = 0;
      const lv = this.level[min[k] >> 1];
      if (lv > btLevel) btLevel = lv;
      lvlSeen.add(lv);
    }
    this.varInc *= 1 / this.decay;
    return { learnt: min, btLevel, lbd: lvlSeen.size + 1 };
  }
  minimize(learnt, cache) {
    if (learnt.length <= 2) return learnt;
    const seen = this.seen;
    for (let k = 0; k < learnt.length; k++) seen[learnt[k] >> 1] = 1;
    const out = this._minOutBuf; out.length = 1; out[0] = learnt[0];
    const stack = [];
    const visited = this._minVisited;
    for (let k = 1; k < learnt.length; k++) {
      const lit = learnt[k], v = lit >> 1;
      if (this.level[v] === 0) { out.push(lit); continue; }
      if (this.reasonKind[v] === 0) { out.push(lit); continue; }
      stack.length = 0;
      const stamp = ++this._minStamp;
      stack.push(v);
      let ok = true;
      while (stack.length && ok) {
        const u = stack.pop();
        if (visited[u] === stamp) continue;
        visited[u] = stamp;
        const rl = this.reasonLits(this.assign[u] === 1 ? u * 2 : u * 2 + 1, cache);
        for (let i = 0; i < rl.length; i++) {
          const rv = rl[i] >> 1;
          if (rv === u) continue;
          if (this.level[rv] === 0) continue;
          if (seen[rv]) continue;
          if (this.reasonKind[rv] === 0) { ok = false; break; }
          stack.push(rv);
        }
      }
      if (!ok) out.push(lit);
    }
    for (let k = 0; k < learnt.length; k++) seen[learnt[k] >> 1] = 0;
    return out;
  }
  cancelUntil(lvl) {
    if (this.trailLim.length <= lvl) return;
    const target = this.trailLim[lvl];
    for (let i = this.trailLen - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.polarity[v] = this.assign[v];
      if (v < this.nCells) {
        const yy = (v / this.W) | 0, xx = v % this.W;
        const wv = this.assign[v] === 1 ? 0x9E3779B1 : 0x85EBCA6B;
        this.unkR[yy]++; this.unkC[xx]++;
        this.hashR[yy] = (this.hashR[yy] - Math.imul(xx + 1, wv)) >>> 0;
        this.hashC[xx] = (this.hashC[xx] - Math.imul(yy + 1, wv)) >>> 0;
        if (this.reasonKind[v] === 2) { this.pendR[yy]++; this.pendC[xx]++; }
      }
      if (v >= this.nCells) {
        const b = this.startBlock[v];
        if (b >= 0) { this.blockCand[b]++; if (this.assign[v] === 1) this.blockPlaced[b] = 0; this.lineStartVer[this.blockLine[b]]++; }
      }
      this.assign[v] = 0; this.reasonKind[v] = 0; this.reasonId[v] = -1; this.trailPos[v] = -1; this.explLits[v] = null;
      if (v >= this.branchLo && v < this.branchHi) this.heapInsert(v);
    }
    this.trailLen = target;
    this.trailLim.length = lvl;
    if (this.qhead > this.trailLen) this.qhead = this.trailLen;
  }
  reduceDB() {
    this._compactFlip = !this._compactFlip;
    if (this._compactFlip) {
      let live = 0;
      for (let li = 0; li < this.wLen.length; li++) {
        const base = this.wStart[li], wl = this.wLen[li];
        let j = 0;
        for (let i = 0; i < wl; i += 2) {
          const a0 = this.wPool[base + i];
          const ci = (a0 & 1) ? this.wPool[base + i + 1] : (a0 >> 1);
          if (!this.cDel[ci]) { this.wPool[base + j] = a0; this.wPool[base + j + 1] = this.wPool[base + i + 1]; j += 2; }
        }
        this.wLen[li] = j;
        live += j;
      }
      if (this.wPoolLen > live * 2 + 1000000) {
        const np = new Int32Array(Math.max(live + (live >> 2), 1 << 20));
        let w = 0;
        for (let li = 0; li < this.wLen.length; li++) {
          const base = this.wStart[li], wl = this.wLen[li];
          this.wStart[li] = w;
          for (let i = 0; i < wl; i++) np[w++] = this.wPool[base + i];
          this.wCap[li] = wl + 4;
          w += 4;
        }
        this.wPool = np; this.wPoolLen = w;
      }
    }
    const keep = new Set();
    for (let v = 0; v < this.n; v++) if (this.assign[v] !== 0 && this.reasonKind[v] === 1) keep.add(this.reasonId[v]);
    const sorted = this.learnts.filter(ci => !this.cDel[ci]).sort((a, b) => (this.cLbd[a] - this.cLbd[b]) || (this.cLen[a] - this.cLen[b]));
    for (let i = 0; i < sorted.length >> 1; i++) keep.add(sorted[i]);
    for (const ci of sorted) if (this.cLbd[ci] <= 5) keep.add(ci);
    for (const ci of sorted) if (!keep.has(ci)) this.cDel[ci] = 1;
    this.learnts = this.learnts.filter(ci => !this.cDel[ci]);
    // compact clause data: drop deleted learnt literals
    let liveLits = 0;
    for (let ci = 0; ci < this.nClauses; ci++) if (!this.cDel[ci]) liveLits += this.cLen[ci];
    if (this.cDataLen > liveLits * 2 + 1000000) {
      const nd = new Int32Array(Math.max(liveLits + (liveLits >> 2), 1 << 20));
      let w = 0;
      for (let ci = 0; ci < this.nClauses; ci++) {
        if (this.cDel[ci]) continue;
        const o = this.cOff[ci], l = this.cLen[ci];
        this.cOff[ci] = w;
        for (let k = 0; k < l; k++) nd[w++] = this.cData[o + k];
      }
      this.cData = nd; this.cDataLen = w;
    }
  }
  _luby(i) { let k = 1; while ((1 << k) - 1 < i + 1) k++; if (i + 1 === (1 << k) - 1) return 1 << (k - 1); return this._luby(i - (1 << (k - 1)) + 1); }
  probeRound() {
    let budget = this.probeBudget;
    const cands = [];
    for (let b = 0; b < this.blocks.length; b++) {
      if (this.blockPlaced[b]) continue;
      const c = this.blockCand[b];
      if (c >= 2 && c <= this.probeMaxCand) cands.push(b);
    }
    cands.sort((a, b) => (this.blockCand[a] - this.blockCand[b]) || (a - b));
    for (const b of cands) {
      if (budget <= 0) break;
      if (this.blockPlaced[b]) continue;
      for (const v of this.blocks[b].vars) {
        if (budget <= 0) break;
        if (this.assign[v] !== 0) continue;
        budget--;
        this.probes++;
        this.trailLim.push(this.trailLen);
        this.enqueue(v * 2, 0, -1);
        const conf = this.propagate();
        if (conf) {
          this.conflicts++;
          this.probeFailed++;
          const { learnt, btLevel, lbd } = this.analyze(conf);
          this.cancelUntil(0);
          if (learnt.length === 1) {
            this.addClause(learnt, true, lbd);
            if (!this.ok) return 'unsat';
          } else {
            const ci = this.addClause(learnt, true, lbd);
            if (!this.enqueue(learnt[0], 1, ci)) return 'unsat';
          }
          const conf2 = this.propagate();
          if (conf2) return 'unsat';
          break;
        } else {
          const impact = this.trailLen;
          this.cancelUntil(0);
          if (impact > 60) this.bump(v);
        }
      }
    }
    this.lastProbeConf = this.conflicts;
    return null;
  }
  solve(confLimit) {
    if (!this.ok) return 'unsat';
    let conf = this.propagate();
    if (conf && this.trailLim.length === 0) return 'unsat';
    if (this.probeEnabled && this.trailLen === 0 && !conf) { const pr = this.probeRound(); if (pr === 'unsat') return 'unsat'; conf = this.propagate(); if (conf && this.trailLim.length === 0) return 'unsat'; }
    let needProp = !conf;
    while (this.conflicts < confLimit) {
      if (needProp) conf = this.propagate();
      needProp = true;
      if (conf) {
        this.conflicts++;
        if (conf.kind === 'line') this.lineConflicts++;
        if (this.trailLim.length === 0) return 'unsat';
        const { learnt, btLevel, lbd } = this.analyze(conf);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0], 0, -1)) return 'unsat';
        } else {
          const ci = this.addClause(learnt, true, lbd);
          this.enqueue(learnt[0], 1, ci);
        }
        if (this.learnts.length > this.maxLearnts) { this.reduceDB(); this.maxLearnts = Math.floor(this.maxLearnts * 1.1) + 100; }
        if (this.restartMode === 'glucose') {
          this._gq.push(lbd); this._gsum += lbd; this._gcnt++;
          if (this._gq.length > 50) this._gq.shift();
          if (this._gq.length === 50 && this.trailLim.length > 0) {
            const avg = this._gq.reduce((a, b) => a + b, 0) / 50;
            if (avg > (this._gsum / this._gcnt) * 1.2) { this.cancelUntil(0); this._gq = []; if (this.probeEnabled && this.conflicts - this.lastProbeConf >= this.probeInterval) { const pr = this.probeRound(); if (pr === 'unsat') return 'unsat'; } }
          }
        } else {
          if (this.conflicts - this._rc >= 100 * this._luby(this._li)) { this._li++; this.cancelUntil(0); this._rc = this.conflicts; if (this.probeEnabled && this.conflicts - this.lastProbeConf >= this.probeInterval) { const pr = this.probeRound(); if (pr === 'unsat') return 'unsat'; } }
        }
      } else {
        if (this.trailLen > this.bestTrail) {
          this.bestTrail = this.trailLen;
          if (this.optsDiag) this.bestSnap = Int8Array.from(this.assign);
          if (this.useTarget) for (let i = 0; i < this.trailLen; i++) { const v = this.trail[i] >> 1; this.polarity[v] = this.assign[v]; }
        }
        let v = -1;
        while (this.heapLen > 0) { const cand = this.heapPopMax(); if (cand >= 0 && this.assign[cand] === 0) { v = cand; break; } }
        if (v === -1) {
          // all branch vars assigned: check cells
          let rem = -1;
          for (let vv = 0; vv < this.nCells; vv++) if (this.assign[vv] === 0) { rem = vv; break; }
          if (rem === -1) {
            const g = new Int8Array(this.nCells);
            for (let i2 = 0; i2 < this.nCells; i2++) g[i2] = this.assign[i2] === 1 ? FIL : EMP;
            if (verify(this.P, g)) return 'sat';
            // hash-skip may have missed a line conflict: force full line check
            this.lastHashR.fill(0xFFFFFFFF); this.lastHashC.fill(0xFFFFFFFF);
            this.pendR.fill(1); this.pendC.fill(1);
            conf = this.propagate();
            if (conf) { needProp = false; continue; }
            return 'sat';
          }
          v = rem;
        }
        this.decisions++;
        this.trailLim.push(this.trailLen);
        this.enqueue(v * 2 + (this.polarity[v] === 1 ? 0 : 1), 0, -1);
      }
    }
    return 'unknown';
  }
}


// ---------- fallback grid: line-propagation fixpoint ----------
function fallbackGrid(P) {
  const { W, H, rows, cols } = P;
  const g = new Int8Array(W * H);
  const rowBuf = new Int8Array(W), rowOut = new Int8Array(W);
  const colBuf = new Int8Array(H), colOut = new Int8Array(H);
  let budget = 20000;
  const caches = [];
  for (let i = 0; i < H + W; i++) caches.push(makeLineCache());
  for (;;) {
    let any = false;
    for (let y = 0; y < H; y++) {
      const off = y * W;
      for (let x = 0; x < W; x++) rowBuf[x] = g[off + x];
      if (--budget < 0) return g;
      if (!solveLineCached(rowBuf, W, rows[y], rowOut, caches[y])) return g;
      for (let x = 0; x < W; x++) if (g[off + x] === UNK && rowOut[x] !== UNK) { g[off + x] = rowOut[x]; any = true; }
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x];
      if (--budget < 0) return g;
      if (!solveLineCached(colBuf, H, cols[x], colOut, caches[H + x])) return g;
      for (let y = 0; y < H; y++) if (g[y * W + x] === UNK && colOut[y] !== UNK) { g[y * W + x] = colOut[y]; any = true; }
    }
    if (!any) return g;
  }
}
function gridOf(solver) {
  const g = new Int8Array(solver.nCells);
  for (let i = 0; i < g.length; i++) g[i] = solver.assign[i] === 1 ? FIL : EMP;
  return g;
}

// ---------- main ----------
const CONF_POOL = 89000;
const STAGE1A_GRANT = 2000;
const STAGE1B_GRANT = 3000;
const FOCUS_GRANT = 8000;
const PUZZLE_CAP = 90000;
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, P: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
function writeGrid(id, P, grid) {
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let s = '';
    for (let x = 0; x < P.W; x++) s += grid[y * P.W + x] === FIL ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
const states = new Map();
let pool = CONF_POOL;
for (const { id, P } of puzzles) {
  states.set(id, { id, P, enc: null, insts: [], solved: false, spent: 0 });
  writeGrid(id, P, fallbackGrid(P));
}
function grantSolve(st, inst, grant) {
  const g = Math.min(grant, pool);
  if (g <= 0) return 'cap';
  const before = inst.solver.conflicts;
  const r = inst.solver.solve(inst.solver.conflicts + g);
  const used = inst.solver.conflicts - before;
  pool -= used;
  st.spent += used;
  if (used === 0 && r !== 'sat') inst.cool = 1000000;
  inst.progress = inst.solver.bestTrail / inst.solver.n;
  if (r === 'sat') {
    st.solved = true;
    writeGrid(st.id, st.P, gridOf(inst.solver));
    st.insts = [];
    st.enc = null;
  }
  return r;
}
function makeInst(st, opts) {
  if (!st.enc) st.enc = encodeSAT(st.P);
  const inst = { solver: new Solver2(st.P, st.enc, opts), progress: 0, stall: 0, cool: 0 };
  st.insts.push(inst);
  return inst;
}
// Stage 1: probe instance per puzzle, two grants; keep only best-velocity instance
const stage1Vel = new Map();
const stage1Prog = new Map();
let keptId = null, keptVel = -1;
for (const { id } of puzzles) {
  const st = states.get(id);
  const inst = makeInst(st, { probe: true });
  grantSolve(st, inst, STAGE1A_GRANT);
  if (st.solved) continue;
  const p1 = inst.progress;
  grantSolve(st, inst, STAGE1B_GRANT);
  if (st.solved) continue;
  const vel = inst.progress - p1;
  stage1Vel.set(id, vel);
  stage1Prog.set(id, inst.progress);
  if (vel > keptVel) {
    if (keptId) { const ks = states.get(keptId); ks.insts = []; ks.enc = null; }
    keptId = id; keptVel = vel;
  } else {
    st.insts = []; st.enc = null;
  }
}
// Stage 2: global focus rounds across unsolved puzzles.
// Priority: stage-1 velocity (+bonus for <=52-side puzzles), cooled after
// two consecutive low-gain grants so stalled puzzles cannot starve others.
// At most 2 solver instances stay alive; dropped instances are recreated
// deterministically (stage-1 grants replay to the identical state).
{
  const focusStates = puzzles.map(p => states.get(p.id)).filter(st => !st.solved);
  for (const st of focusStates) {
    st.lowStreak = 0; st.coolRounds = 0;
    st.focusKey = (stage1Vel.get(st.id) ?? 0) + (Math.max(st.P.W, st.P.H) <= 52 ? 0.04 : 0);
  }
  const liveCount = () => focusStates.filter(st => st.insts.length).length;
  while (pool > 0) {
    let best = null;
    for (const st of focusStates) {
      if (st.solved || st.spent >= PUZZLE_CAP || st.coolRounds > 0) continue;
      if (!best || st.focusKey > best.focusKey ||
          (st.focusKey === best.focusKey && (stage1Prog.get(st.id) ?? 0) > (stage1Prog.get(best.id) ?? 0))) best = st;
    }
    if (!best) {
      let anyLeft = false;
      for (const st of focusStates) if (!st.solved && st.spent < PUZZLE_CAP) { st.coolRounds = 0; anyLeft = true; }
      if (!anyLeft) break;
      continue;
    }
    if (!best.insts.length) {
      if (liveCount() >= 1) {
        let drop = null;
        for (const st of focusStates) {
          if (st === best || !st.insts.length) continue;
          if (!drop || st.focusKey < drop.focusKey) drop = st;
        }
        if (drop) { drop.insts = []; drop.enc = null; }
      }
      const inst = makeInst(best, { probe: true });
      const prevProg = 0;
      grantSolve(best, inst, STAGE1A_GRANT + STAGE1B_GRANT);
      if (!best.solved) {
        if (inst.progress - prevProg < 0.01) best.lowStreak++;
        else best.lowStreak = 0;
        if (best.lowStreak >= 2) { best.coolRounds = 2; best.lowStreak = 0; }
      }
    } else {
      const inst = best.insts[0];
      const prevProg = inst.progress;
      grantSolve(best, inst, FOCUS_GRANT);
      if (!best.solved) {
        if (inst.progress - prevProg < 0.01) best.lowStreak++;
        else best.lowStreak = 0;
        if (best.lowStreak >= 2) { best.coolRounds = 2; best.lowStreak = 0; }
      }
    }
    best.enc = null;
    for (const st of focusStates) if (st !== best && st.coolRounds > 0) st.coolRounds--;
  }
  for (const st of focusStates) { st.insts = []; st.enc = null; }
}
