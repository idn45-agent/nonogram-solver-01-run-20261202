// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Exact DP line solver + propagation + contradiction probing DFS for small/medium puzzles;
// a CDCL SAT solver (block-start encoding, VSIDS, LBD clause management, Glucose/Luby
// restarts, target phases) for large puzzles; min-conflicts repair as fallback.
// All budgets are in deterministic work units (line solves / SAT conflicts):
// no clock, no unseeded randomness -> two runs produce byte-identical output.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNK = 0, FIL = 1, EMP = 2;

// ---------- puzzle ----------
function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [W, H] = lines[0].split(' ').map(Number);
  const clue = (l) => (l.trim() === '0' ? [] : l.trim().split(' ').map(Number));
  return {
    W, H,
    rows: lines.slice(1, 1 + H).map(clue),
    cols: lines.slice(1 + H, 1 + H + W).map(clue),
  };
}
function lineClueOf(arr, off, stride, L) {
  const out = [];
  let run = 0;
  for (let i = 0; i < L; i++) {
    if (arr[off + i * stride] === FIL) run++;
    else if (run > 0) { out.push(run); run = 0; }
  }
  if (run > 0) out.push(run);
  return out;
}
function verify(P, g) {
  for (let y = 0; y < P.H; y++) {
    const c = lineClueOf(g, y * P.W, 1, P.W);
    if (c.length !== P.rows[y].length || c.some((v, i) => v !== P.rows[y][i])) return false;
  }
  for (let x = 0; x < P.W; x++) {
    const c = lineClueOf(g, x, P.W, P.H);
    if (c.length !== P.cols[x].length || c.some((v, i) => v !== P.cols[x][i])) return false;
  }
  return true;
}

// ---------- exact line solver (forward/backward block-placement DP) ----------
const _fwd = new Uint8Array(80 * 90);
const _bwd = new Uint8Array(80 * 90);
const _mark = new Int32Array(90);
const _ePre = new Int32Array(90);
const _fPre = new Int32Array(90);
function solveLine(line, L, clue, out) {
  const k = clue.length;
  for (let i = 0; i < L; i++) {
    _ePre[i + 1] = _ePre[i] + (line[i] === EMP ? 1 : 0);
    _fPre[i + 1] = _fPre[i] + (line[i] === FIL ? 1 : 0);
  }
  const noE = (a, b) => _ePre[b] - _ePre[a] === 0;
  const noF = (a, b) => _fPre[b] - _fPre[a] === 0;
  const W1 = L + 1, W2 = L + 2;
  for (let i = 0; i <= L; i++) _fwd[i] = noF(0, i) ? 1 : 0;
  for (let j = 1; j <= k; j++) {
    const len = clue[j - 1], base = j * W1, prev = (j - 1) * W1;
    _fwd[base] = 0;
    for (let i = 1; i <= L; i++) {
      let ok = _fwd[base + i - 1] === 1 && line[i - 1] !== FIL;
      const s = i - len;
      if (!ok && s >= 0 && noE(s, i)) {
        ok = j === 1 ? _fwd[s] === 1 : (s >= 1 && line[s - 1] !== FIL && _fwd[prev + s - 1] === 1);
      }
      _fwd[base + i] = ok ? 1 : 0;
    }
  }
  if (_fwd[k * W1 + L] !== 1) return false;
  for (let i = 0; i <= L; i++) _bwd[k * W2 + i] = noF(i, L) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    _bwd[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let ok = line[i] !== FIL && _bwd[base + i + 1] === 1;
      const e = i + len;
      if (!ok && e <= L && noE(i, e)) {
        ok = j === k - 1 ? _bwd[next + e] === 1 : (e < L && line[e] !== FIL && _bwd[next + e + 1] === 1);
      }
      _bwd[base + i] = ok ? 1 : 0;
    }
  }
  for (let c = 0; c <= L; c++) _mark[c] = 0;
  for (let c = 0; c < L; c++) {
    let ce = 0;
    if (line[c] !== FIL) {
      for (let j = 0; j <= k; j++) if (_fwd[j * W1 + c] === 1 && _bwd[j * W2 + c + 1] === 1) { ce = 1; break; }
    }
    out[c] = ce; // temp store canEmpty
  }
  for (let j = 0; j < k; j++) {
    const len = clue[j];
    for (let s = 0; s + len <= L; s++) {
      if (!noE(s, s + len)) continue;
      const left = j === 0 ? _fwd[s] === 1 : (s >= 1 && line[s - 1] !== FIL && _fwd[j * W1 + s - 1] === 1);
      if (!left) continue;
      const e = s + len;
      const right = j === k - 1 ? _bwd[k * W2 + e] === 1 : (e < L && line[e] !== FIL && _bwd[(j + 1) * W2 + e + 1] === 1);
      if (!right) continue;
      _mark[s]++; _mark[e]--;
    }
  }
  let run = 0;
  for (let c = 0; c < L; c++) {
    run += _mark[c];
    const f = run > 0, e = out[c] === 1;
    if (!f && !e) return false;
    out[c] = f && e ? UNK : f ? FIL : EMP;
  }
  return true;
}

// ---------- propagation ----------
function makeCtx(P) {
  return {
    P,
    work: 0,
    rowBuf: new Int8Array(P.W), rowOut: new Int8Array(P.W),
    colBuf: new Int8Array(P.H), colOut: new Int8Array(P.H),
    rd: new Uint8Array(P.H), cd: new Uint8Array(P.W),
  };
}
function propagate(ctx, g, budget, dirtyR, dirtyC) {
  const { W, H, rows, cols } = ctx.P;
  const rd = ctx.rd, cd = ctx.cd;
  rd.fill(0); cd.fill(0);
  if (dirtyR === null) rd.fill(1); else for (const y of dirtyR) rd[y] = 1;
  if (dirtyC === null) cd.fill(1); else for (const x of dirtyC) cd[x] = 1;
  let more = true;
  while (more) {
    more = false;
    for (let y = 0; y < H; y++) {
      if (!rd[y]) continue;
      rd[y] = 0;
      let unk = 0;
      const off = y * W;
      for (let x = 0; x < W; x++) { const v = g[off + x]; ctx.rowBuf[x] = v; if (v === UNK) unk++; }
      if (unk === 0) continue;
      if (++ctx.work > budget) return 'stuck';
      if (!solveLine(ctx.rowBuf, W, rows[y], ctx.rowOut)) return 'contra';
      for (let x = 0; x < W; x++) {
        if (ctx.rowOut[x] !== ctx.rowBuf[x]) { g[off + x] = ctx.rowOut[x]; cd[x] = 1; more = true; }
      }
    }
    for (let x = 0; x < W; x++) {
      if (!cd[x]) continue;
      cd[x] = 0;
      let unk = 0;
      for (let y = 0; y < H; y++) { const v = g[y * W + x]; ctx.colBuf[y] = v; if (v === UNK) unk++; }
      if (unk === 0) continue;
      if (++ctx.work > budget) return 'stuck';
      if (!solveLine(ctx.colBuf, H, cols[x], ctx.colOut)) return 'contra';
      for (let y = 0; y < H; y++) {
        if (ctx.colOut[y] !== ctx.colBuf[y]) { g[y * W + x] = ctx.colOut[y]; rd[y] = 1; more = true; }
      }
    }
  }
  for (let i = 0; i < g.length; i++) if (g[i] === UNK) return 'stuck';
  return verify(ctx.P, g) ? 'solved' : 'contra';
}
function trial(ctx, g, cell, val, budget) {
  const t = g.slice();
  t[cell] = val;
  const st = propagate(ctx, t, budget, [((cell / ctx.P.W) | 0)], [cell % ctx.P.W]);
  return { g: t, st };
}
function countNew(a, b) {
  let n = 0;
  for (let i = 0; i < a.length; i++) if (b[i] === UNK && a[i] !== UNK) n++;
  return n;
}
function probeRound(ctx, g, budget, maxCells) {
  let bestCell = -1, bestScore = -1, bestVal = FIL;
  let tested = 0;
  let movedAny = false;
  for (let cell = 0; cell < g.length; cell++) {
    if (g[cell] !== UNK) continue;
    if (ctx.work > budget || tested >= maxCells) break;
    tested++;
    const a = trial(ctx, g, cell, FIL, budget);
    if (a.st === 'solved') { g.set(a.g); return { st: 'solved' }; }
    const b = trial(ctx, g, cell, EMP, budget);
    if (b.st === 'solved' && a.st === 'contra') { g.set(b.g); return { st: 'solved' }; }
    if (a.st === 'contra' && b.st === 'contra') return { st: 'contra' };
    if (a.st === 'contra') { g.set(b.g); movedAny = true; continue; }
    if (b.st === 'contra') { g.set(a.g); movedAny = true; continue; }
    const na = countNew(a.g, g), nb = countNew(b.g, g);
    const score = Math.min(na, nb) * 1000 + na + nb;
    if (score > bestScore) { bestScore = score; bestCell = cell; bestVal = na >= nb ? FIL : EMP; }
    let changed = false;
    for (let i = 0; i < g.length; i++) {
      if (g[i] === UNK && a.g[i] !== UNK && a.g[i] === b.g[i]) { g[i] = a.g[i]; changed = true; }
    }
    if (changed) {
      movedAny = true;
      const st = propagate(ctx, g, budget, null, null);
      if (st !== 'stuck') return { st };
    }
  }
  return { st: 'stuck', movedAny, bestCell, bestVal };
}
function branchCell(P, g) {
  const { W, H } = P;
  let best = -1, bestN = Infinity;
  for (let y = 0; y < H; y++) {
    let n = 0, first = -1;
    for (let x = 0; x < W; x++) if (g[y * W + x] === UNK) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  for (let x = 0; x < W; x++) {
    let n = 0, first = -1;
    for (let y = 0; y < H; y++) if (g[y * W + x] === UNK) { n++; if (first < 0) first = y * W + x; }
    if (n > 0 && n < bestN) { bestN = n; best = first; }
  }
  return best;
}
// DFS with full probing at every node; branch on highest-impact probed cell.
function dfsProbe(ctx, g, budget, depth) {
  if (ctx.work > budget) return null;
  let st = propagate(ctx, g, budget, null, null);
  if (st === 'solved') return g;
  if (st === 'contra') return null;
  let branch = -1, branchVal = FIL;
  for (let round = 0; round < 24; round++) {
    const pr = probeRound(ctx, g, budget, Infinity);
    if (pr.st === 'solved') return g;
    if (pr.st === 'contra') return null;
    if (ctx.work > budget) return null;
    if (pr.bestCell >= 0) { branch = pr.bestCell; branchVal = pr.bestVal; }
    if (!pr.movedAny) break;
  }
  const cell = branch >= 0 ? branch : branchCell(ctx.P, g);
  if (cell < 0) return verify(ctx.P, g) ? g : null;
  const order = branch >= 0 ? [branchVal, branchVal === FIL ? EMP : FIL] : [FIL, EMP];
  for (const v of order) {
    const t = g.slice(); t[cell] = v;
    const r = dfsProbe(ctx, t, budget, depth + 1);
    if (r) return r;
    if (ctx.work > budget) return null;
  }
  return null;
}

// ---------- line cost + repair (min-conflicts fallback) ----------
const _dp = new Int32Array(90 * 90);
const _pf = new Int32Array(90);
function lineCost(cells, L, clue) {
  const k = clue.length;
  const INF = 1e9;
  for (let i = 0; i < L; i++) _pf[i + 1] = _pf[i] + (cells[i] === FIL ? 1 : 0);
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) _dp[k * W2 + i] = _pf[L] - _pf[i];
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    for (let i = L - 1; i >= 0; i--) {
      let best = (cells[i] === FIL ? 1 : 0) + _dp[base + i + 1];
      const e = i + len;
      if (e <= L) {
        const c = len - (_pf[e] - _pf[i]);
        let rest;
        if (j === k - 1) rest = _dp[next + e];
        else if (e < L) rest = (cells[e] === FIL ? 1 : 0) + _dp[next + e + 1];
        else rest = INF;
        if (c + rest < best) best = c + rest;
      }
      _dp[base + i] = best;
    }
  }
  return _dp[0];
}
const _cnt = new Float64Array(90 * 90);
function samplePlacement(L, clue, rnd, out) {
  const k = clue.length;
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) _cnt[k * W2 + i] = 1;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    _cnt[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = _cnt[base + i + 1];
      const e = i + len;
      if (e <= L) v += j === k - 1 ? _cnt[next + e] : (e < L ? _cnt[next + e + 1] : 0);
      _cnt[base + i] = v;
    }
  }
  out.fill(EMP);
  let j = 0, i = 0;
  while (j < k) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    const e = i + len;
    const wSkip = _cnt[base + i + 1];
    const wTake = e <= L ? (j === k - 1 ? _cnt[next + e] : (e < L ? _cnt[next + e + 1] : 0)) : 0;
    if (wTake > 0 && rnd() * (wSkip + wTake) < wTake) {
      for (let t = i; t < e; t++) out[t] = FIL;
      i = e + 1; j++;
    } else i++;
  }
  return out;
}
function makeRnd(P, salt) {
  let seed = 2166136261 >>> 0;
  const mix = (n) => { seed ^= (n + 1) * 16777619; seed = Math.imul(seed, 16777619) >>> 0; };
  mix(P.W); mix(P.H); mix(salt);
  for (const c of P.rows) { mix(c.length); for (const v of c) mix(v); }
  for (const c of P.cols) { mix(c.length); for (const v of c) mix(v); }
  let rs = seed || 1;
  return () => { rs ^= rs << 13; rs ^= rs >>> 17; rs ^= rs << 5; rs >>>= 0; return rs / 4294967296; };
}
function repair(ctx, seedGrid, budget) {
  const { W, H, rows, cols } = ctx.P;
  const rnd = makeRnd(ctx.P, 7);
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);
  const rowCost = new Int32Array(H), colCost = new Int32Array(W);
  const g = new Int8Array(W * H);
  const pl = new Int8Array(Math.max(W, H));
  const computeRow = (y) => { for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x]; return lineCost(rowBuf, W, rows[y]); };
  const computeCol = (x) => { for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x]; return lineCost(colBuf, H, cols[x]); };
  const K = 20;
  let restart = 0;
  while (ctx.work <= budget) {
    for (let y = 0; y < H; y++) {
      samplePlacement(W, rows[y], rnd, pl);
      for (let x = 0; x < W; x++) g[y * W + x] = pl[x];
    }
    for (let i = 0; i < g.length; i++) if (seedGrid[i] !== UNK) g[i] = seedGrid[i];
    let total = 0;
    for (let y = 0; y < H; y++) { rowCost[y] = computeRow(y); total += rowCost[y]; }
    for (let x = 0; x < W; x++) { colCost[x] = computeCol(x); total += colCost[x]; }
    ctx.work += (H + W) * 2;
    let bestTotal = total, stallSweeps = 0;
    const order = new Int32Array(Math.max(W, H));
    while (total > 0 && ctx.work <= budget && stallSweeps <= 25) {
      const sweepStart = total;
      for (let y = 0; y < H; y++) order[y] = y;
      for (let i = H - 1; i > 0; i--) { const j = (rnd() * (i + 1)) | 0; const t = order[i]; order[i] = order[j]; order[j] = t; }
      for (let oi = 0; oi < H; oi++) {
        const y = order[oi];
        if (rowCost[y] === 0 && rnd() < 0.7) continue;
        for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x];
        let bestDelta = 0, bestPl = null;
        for (let s = 0; s < K; s++) {
          samplePlacement(W, rows[y], rnd, pl);
          for (let x = 0; x < W; x++) if (seedGrid[y * W + x] !== UNK) pl[x] = seedGrid[y * W + x];
          let delta = -rowCost[y];
          for (let x = 0; x < W; x++) {
            if (pl[x] === rowBuf[x]) continue;
            const old = g[y * W + x]; g[y * W + x] = pl[x];
            delta += computeCol(x) - colCost[x];
            g[y * W + x] = old;
            ctx.work += 2;
            if (delta >= bestDelta) break;
          }
          if (delta < bestDelta) { bestDelta = delta; bestPl = pl.slice(0, W); }
          if (ctx.work > budget) break;
        }
        if (bestPl) {
          for (let x = 0; x < W; x++) g[y * W + x] = bestPl[x];
          total += bestDelta;
          rowCost[y] = computeRow(y);
          for (let x = 0; x < W; x++) colCost[x] = computeCol(x);
          ctx.work += (W + 1) * 2;
        }
        if (total === 0 || ctx.work > budget) break;
      }
      if (total === 0) break;
      for (let x = 0; x < W; x++) order[x] = x;
      for (let i = W - 1; i > 0; i--) { const j = (rnd() * (i + 1)) | 0; const t = order[i]; order[i] = order[j]; order[j] = t; }
      for (let oi = 0; oi < W; oi++) {
        const x = order[oi];
        if (colCost[x] === 0 && rnd() < 0.7) continue;
        for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x];
        let bestDelta = 0, bestPl = null;
        for (let s = 0; s < K; s++) {
          samplePlacement(H, cols[x], rnd, pl);
          for (let y = 0; y < H; y++) if (seedGrid[y * W + x] !== UNK) pl[y] = seedGrid[y * W + x];
          let delta = -colCost[x];
          for (let y = 0; y < H; y++) {
            if (pl[y] === colBuf[y]) continue;
            const old = g[y * W + x]; g[y * W + x] = pl[y];
            delta += computeRow(y) - rowCost[y];
            g[y * W + x] = old;
            ctx.work += 2;
            if (delta >= bestDelta) break;
          }
          if (delta < bestDelta) { bestDelta = delta; bestPl = pl.slice(0, H); }
          if (ctx.work > budget) break;
        }
        if (bestPl) {
          for (let y = 0; y < H; y++) g[y * W + x] = bestPl[y];
          total += bestDelta;
          colCost[x] = computeCol(x);
          for (let y = 0; y < H; y++) rowCost[y] = computeRow(y);
          ctx.work += (H + 1) * 2;
        }
        if (total === 0 || ctx.work > budget) break;
      }
      for (let it = 0; it < 30 && total > 0 && ctx.work <= budget; it++) {
        const vc = [];
        for (let y = 0; y < H; y++) if (rowCost[y] > 0) vc.push(y);
        if (vc.length === 0) break;
        const vy = vc[(rnd() * vc.length) | 0];
        let bc = -1, bd = Infinity;
        for (let x = 0; x < W; x++) {
          const i = vy * W + x;
          if (seedGrid[i] !== UNK) continue;
          const old = g[i]; g[i] = old === FIL ? EMP : FIL;
          const d = (computeRow(vy) - rowCost[vy]) + (computeCol(x) - colCost[x]);
          g[i] = old; ctx.work += 4;
          if (d < bd) { bd = d; bc = i; }
        }
        if (bc < 0) break;
        const bx = bc % W;
        g[bc] = g[bc] === FIL ? EMP : FIL;
        const nrc = computeRow(vy), ncc = computeCol(bx);
        total += (nrc - rowCost[vy]) + (ncc - colCost[bx]); rowCost[vy] = nrc; colCost[bx] = ncc;
      }
      if (total < bestTotal) { bestTotal = total; stallSweeps = 0; } else stallSweeps++;
      if (total === sweepStart) stallSweeps++;
    }
    if (total === 0 && verify(ctx.P, g)) return g.slice();
    restart++;
    if (restart > 40) break;
  }
  return null;
}

// ---------- CDCL SAT solver (block-start encoding) ----------
// Variables: cells (y*W+x), then per line per block a start variable for each feasible
// start position. Clauses: exactly one start per block, block ordering, start -> cells,
// cell filled -> some covering start. Solver: watched literals with blockers, VSIDS
// (decay 0.95), phase saving + target phases, LBD-based clause deletion, restarts.
function encodeSAT(P) {
  const { W, H, rows, cols } = P;
  let nVars = W * H;
  const clauses = [];
  const cellLit = (x, y, neg) => (y * W + x) * 2 + (neg ? 1 : 0);
  const newVar = () => nVars++;
  function encodeLine(clue, L, getCell) {
    const k = clue.length;
    if (k === 0) { for (let i = 0; i < L; i++) clauses.push([getCell(i, true)]); return; }
    const total = clue.reduce((a, b) => a + b, 0);
    const slack = L - total - (k - 1);
    const lo = []; let acc = 0;
    for (let j = 0; j < k; j++) { lo.push(acc); acc += clue[j] + 1; }
    const starts = [];
    for (let j = 0; j < k; j++) {
      const arr = [];
      for (let s = lo[j]; s <= lo[j] + slack; s++) arr.push(newVar());
      starts.push(arr);
      clauses.push(arr.map((v) => v * 2));
      for (let a = 0; a < arr.length; a++) for (let b = a + 1; b < arr.length; b++) clauses.push([arr[a] * 2 + 1, arr[b] * 2 + 1]);
      for (let si = 0; si < arr.length; si++) {
        const s = lo[j] + si, v = arr[si];
        for (let t = s; t < s + clue[j]; t++) clauses.push([v * 2 + 1, getCell(t, false)]);
        if (s > 0) clauses.push([v * 2 + 1, getCell(s - 1, true)]);
        if (s + clue[j] < L) clauses.push([v * 2 + 1, getCell(s + clue[j], true)]);
      }
      if (j > 0) {
        const prev = starts[j - 1], plen = clue[j - 1];
        for (let si = 0; si < arr.length; si++) {
          const s = lo[j] + si;
          for (let pi = 0; pi < prev.length; pi++) {
            const ps = lo[j - 1] + pi;
            if (ps + plen + 1 > s) clauses.push([arr[si] * 2 + 1, prev[pi] * 2 + 1]);
          }
        }
      }
    }
    for (let i = 0; i < L; i++) {
      const cover = [];
      for (let j = 0; j < k; j++) for (let si = 0; si < starts[j].length; si++) {
        const s = lo[j] + si;
        if (s <= i && i < s + clue[j]) cover.push(starts[j][si] * 2);
      }
      clauses.push([getCell(i, true), ...cover]);
    }
  }
  for (let y = 0; y < H; y++) encodeLine(rows[y], W, (i, neg) => cellLit(i, y, neg));
  const rowStartEnd = nVars;
  for (let x = 0; x < W; x++) encodeLine(cols[x], H, (i, neg) => cellLit(x, i, neg));
  return { nVars, clauses, rowStartEnd };
}

class SatSolver {
  constructor(nVars, clauses, branchLo, branchHi, restartMode) {
    this.n = nVars;
    this.restartMode = restartMode; // 'glucose' | 'v1'
    this.assign = new Int8Array(nVars);
    this.level = new Int32Array(nVars);
    this.reason = new Int32Array(nVars).fill(-1);
    this.activity = new Float64Array(nVars);
    this.polarity = new Int8Array(nVars).fill(1);
    this.trail = []; this.trailLim = [];
    this.qhead = 0;
    this.varInc = 1;
    this.conflicts = 0; this.props = 0;
    this.clauseData = new Int32Array(1 << 20);
    this.clauseDataLen = 0;
    this.clauseOff = []; this.clauseLen = [];
    this.learntFlag = []; this.clauseLbd = [];
    this.watchers = new Array(nVars * 2);
    for (let i = 0; i < nVars * 2; i++) this.watchers[i] = [];
    this.learnts = [];
    this.maxLearnts = 3000;
    this.seen = new Uint8Array(nVars);
    this.heap = []; this.heapPos = new Int32Array(nVars).fill(-1);
    this.ok = true;
    for (const c of clauses) this.addClause(c, false, 0);
    for (let v = branchLo; v < branchHi; v++) if (this.assign[v] === 0) this.heapInsert(v);
    this._rc = 0; this._li = 0; this._lw = []; this._ls = 0; this._gq = []; this._gsum = 0; this._gcnt = 0;
    this._bestTrail = 0;
  }
  heapInsert(v) {
    if (this.heapPos[v] >= 0) return;
    this.heapPos[v] = this.heap.length; this.heap.push(v); this.heapUp(this.heap.length - 1);
  }
  heapUp(i) {
    const h = this.heap;
    while (i > 0) { const p = (i - 1) >> 1; if (this.activity[h[i]] > this.activity[h[p]]) { const t = h[i]; h[i] = h[p]; h[p] = t; this.heapPos[h[i]] = i; this.heapPos[h[p]] = p; i = p; } else break; }
  }
  heapDown(i) {
    const h = this.heap;
    for (;;) {
      let l = 2 * i + 1, r = l + 1, m = i;
      if (l < h.length && this.activity[h[l]] > this.activity[h[m]]) m = l;
      if (r < h.length && this.activity[h[r]] > this.activity[h[m]]) m = r;
      if (m === i) break;
      const t = h[i]; h[i] = h[m]; h[m] = t; this.heapPos[h[i]] = i; this.heapPos[h[m]] = m; i = m;
    }
  }
  heapRemove(v) {
    const i = this.heapPos[v]; if (i < 0) return;
    const h = this.heap; const last = h.pop(); this.heapPos[v] = -1;
    if (i < h.length) {
      h[i] = last; this.heapPos[last] = i;
      if (i > 0 && this.activity[last] > this.activity[h[(i - 1) >> 1]]) this.heapUp(i); else this.heapDown(i);
    }
  }
  heapPopMax() {
    const h = this.heap; if (h.length === 0) return -1;
    const v = h[0]; const last = h.pop(); this.heapPos[v] = -1;
    if (h.length > 0) { h[0] = last; this.heapPos[last] = 0; this.heapDown(0); }
    return v;
  }
  addClause(lits, learnt, lbd) {
    const ci = this.clauseOff.length;
    const need = this.clauseDataLen + lits.length;
    if (need > this.clauseData.length) {
      const nd = new Int32Array(Math.max(need, this.clauseData.length * 2));
      nd.set(this.clauseData.subarray(0, this.clauseDataLen));
      this.clauseData = nd;
    }
    this.clauseOff.push(this.clauseDataLen);
    this.clauseLen.push(lits.length);
    for (let k = 0; k < lits.length; k++) this.clauseData[this.clauseDataLen++] = lits[k];
    this.learntFlag.push(learnt ? 1 : 0);
    this.clauseLbd.push(lbd);
    if (lits.length === 1) {
      if (!this.enqueue(lits[0], ci)) this.ok = false;
    } else {
      this.watchers[lits[0] ^ 1].push(ci, lits[1]);
      this.watchers[lits[1] ^ 1].push(ci, lits[0]);
    }
    if (learnt) this.learnts.push(ci);
    return ci;
  }
  enqueue(lit, reason) {
    const v = lit >> 1; const a = this.assign[v];
    if (a !== 0) return ((a === 1) === ((lit & 1) === 0));
    this.assign[v] = (lit & 1) ? -1 : 1;
    this.level[v] = this.trailLim.length;
    this.reason[v] = reason;
    this.trail.push(lit);
    this.heapRemove(v);
    return true;
  }
  propagate() {
    const assign = this.assign, data = this.clauseData, offs = this.clauseOff, lens = this.clauseLen;
    let confl = -1;
    while (this.qhead < this.trail.length) {
      const p = this.trail[this.qhead++];
      this.props++;
      const ws = this.watchers[p];
      let i = 0, j = 0;
      while (i < ws.length) {
        const ci = ws[i], blocker = ws[i + 1];
        const ba = assign[blocker >> 1];
        if (ba !== 0 && ((ba === 1) === ((blocker & 1) === 0))) { ws[j] = ci; ws[j + 1] = blocker; j += 2; i += 2; continue; }
        const off = offs[ci], len = lens[ci];
        if (data[off] === (p ^ 1)) { data[off] = data[off + 1]; data[off + 1] = p ^ 1; }
        i += 2;
        const first = data[off];
        const fa = assign[first >> 1];
        if (fa !== 0 && ((fa === 1) === ((first & 1) === 0))) { ws[j] = ci; ws[j + 1] = first; j += 2; continue; }
        let found = false;
        for (let k = 2; k < len; k++) {
          const lk = data[off + k]; const la = assign[lk >> 1];
          if (la === 0 || ((la === 1) === ((lk & 1) === 0))) {
            data[off + 1] = lk; data[off + k] = p ^ 1;
            this.watchers[lk ^ 1].push(ci, first);
            found = true; break;
          }
        }
        if (found) continue;
        ws[j] = ci; ws[j + 1] = first; j += 2;
        if (fa !== 0) {
          confl = ci;
          while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; j += 2; i += 2; }
          ws.length = j;
          return confl;
        } else {
          if (!this.enqueue(first, ci)) {
            confl = ci;
            while (i < ws.length) { ws[j] = ws[i]; ws[j + 1] = ws[i + 1]; j += 2; i += 2; }
            ws.length = j;
            return confl;
          }
        }
      }
      ws.length = j;
    }
    return -1;
  }
  cancelUntil(lvl) {
    if (this.trailLim.length <= lvl) return;
    const target = this.trailLim[lvl];
    for (let i = this.trail.length - 1; i >= target; i--) {
      const v = this.trail[i] >> 1;
      this.polarity[v] = this.assign[v];
      this.assign[v] = 0; this.reason[v] = -1;
      this.heapInsert(v);
    }
    this.trail.length = target;
    this.trailLim.length = lvl;
    if (this.qhead > this.trail.length) this.qhead = this.trail.length;
  }
  bump(v) {
    this.activity[v] += this.varInc;
    if (this.activity[v] > 1e100) {
      for (let i = 0; i < this.n; i++) this.activity[i] *= 1e-100;
      this.varInc *= 1e-100;
    }
    if (this.heapPos[v] >= 0) this.heapUp(this.heapPos[v]);
  }
  analyze(confl) {
    const learnt = [0];
    const seen = this.seen, data = this.clauseData, offs = this.clauseOff, lens = this.clauseLen;
    let pathC = 0, p = -1;
    let idx = this.trail.length - 1;
    const curLevel = this.trailLim.length;
    do {
      const off = offs[confl], len = lens[confl];
      for (let k = 0; k < len; k++) {
        const lit = data[off + k]; if (lit === p) continue; const v = lit >> 1;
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
      confl = this.reason[p >> 1];
    } while (pathC > 0);
    learnt[0] = p ^ 1;
    let btLevel = 0;
    const lvlSeen = new Set();
    for (let k = 1; k < learnt.length; k++) {
      seen[learnt[k] >> 1] = 0;
      const lv = this.level[learnt[k] >> 1];
      if (lv > btLevel) btLevel = lv;
      lvlSeen.add(lv);
    }
    this.varInc *= 1 / 0.95;
    return { learnt, btLevel, lbd: lvlSeen.size + 1 };
  }
  reduceDB() {
    const keep = new Set();
    for (let v = 0; v < this.n; v++) if (this.assign[v] !== 0 && this.reason[v] >= 0) keep.add(this.reason[v]);
    const sorted = this.learnts.slice().sort((a, b) => (this.clauseLbd[a] - this.clauseLbd[b]) || (this.clauseLen[a] - this.clauseLen[b]));
    for (let i = 0; i < sorted.length >> 1; i++) keep.add(sorted[i]);
    for (const ci of sorted) if (this.clauseLbd[ci] <= 6) keep.add(ci);
    const oldData = this.clauseData, oldOff = this.clauseOff, oldLen = this.clauseLen, oldFlag = this.learntFlag, oldLbd = this.clauseLbd;
    const remap = new Int32Array(oldOff.length).fill(-1);
    this.clauseDataLen = 0; // compact in place: kept clauses only move forward
    this.clauseOff = []; this.clauseLen = []; this.learntFlag = []; this.clauseLbd = [];
    this.watchers = new Array(this.n * 2);
    for (let i = 0; i < this.n * 2; i++) this.watchers[i] = [];
    this.learnts = [];
    for (let ci = 0; ci < oldOff.length; ci++) {
      if (oldFlag[ci] && !keep.has(ci)) continue;
      const nci = this.clauseOff.length;
      remap[ci] = nci;
      this.clauseOff.push(this.clauseDataLen);
      this.clauseLen.push(oldLen[ci]);
      for (let k = 0; k < oldLen[ci]; k++) this.clauseData[this.clauseDataLen++] = oldData[oldOff[ci] + k];
      this.learntFlag.push(oldFlag[ci]);
      this.clauseLbd.push(oldLbd[ci]);
      if (oldLen[ci] > 1) {
        const o = this.clauseOff[nci];
        this.watchers[this.clauseData[o] ^ 1].push(nci, this.clauseData[o + 1]);
        this.watchers[this.clauseData[o + 1] ^ 1].push(nci, this.clauseData[o]);
      }
      if (oldFlag[ci]) this.learnts.push(nci);
    }
    for (let v = 0; v < this.n; v++) if (this.reason[v] >= 0) this.reason[v] = remap[this.reason[v]];
  }
  _luby(i) { let k = 1; while ((1 << k) - 1 < i + 1) k++; if (i + 1 === (1 << k) - 1) return 1 << (k - 1); return this._luby(i - (1 << (k - 1)) + 1); }
  solve(confLimit) {
    if (!this.ok) return 'unsat';
    while (this.conflicts < confLimit) {
      const confl = this.propagate();
      if (confl >= 0) {
        this.conflicts++;
        if (this.trailLim.length === 0) return 'unsat';
        const { learnt, btLevel, lbd } = this.analyze(confl);
        this.cancelUntil(btLevel);
        if (learnt.length === 1) {
          if (!this.enqueue(learnt[0], -1)) return 'unsat';
        } else {
          const ci = this.addClause(learnt, true, lbd);
          this.enqueue(learnt[0], ci);
        }
        if (this.learnts.length > this.maxLearnts) { this.reduceDB(); this.maxLearnts = Math.floor(this.maxLearnts * 1.1) + 100; }
        if (this.restartMode === 'glucose') {
          this._gq.push(lbd); this._gsum += lbd; this._gcnt++;
          if (this._gq.length > 50) this._gq.shift();
          if (this._gq.length === 50 && this.trailLim.length > 0) {
            const avg = this._gq.reduce((a, b) => a + b, 0) / 50;
            if (avg > (this._gsum / this._gcnt) * 1.2) { this.cancelUntil(0); this._gq = []; }
          }
        } else {
          this._lw.push(lbd); if (this._lw.length > 100) this._lw.shift();
          this._ls += lbd;
          if (this._lw.length === 100 && this.conflicts > 200) {
            const recent = this._lw.reduce((a, b) => a + b, 0) / 100;
            if (recent > (this._ls / this.conflicts) * 1.15 && this.trailLim.length > 0) { this.cancelUntil(0); this._rc = this.conflicts; this._lw = []; }
          }
          if (this.conflicts - this._rc >= 100 * this._luby(this._li)) { this._li++; this.cancelUntil(0); this._rc = this.conflicts; }
        }
      } else {
        if (this.trail.length > this._bestTrail) {
          this._bestTrail = this.trail.length;
          for (let vv = 0; vv < this.n; vv++) if (this.assign[vv] !== 0) this.polarity[vv] = this.assign[vv];
        }
        let v = -1;
        while (this.heap.length > 0) {
          const cand = this.heapPopMax();
          if (this.assign[cand] === 0) { v = cand; break; }
        }
        if (v === -1) {
          let rem = -1;
          for (let vv = 0; vv < this.n; vv++) if (this.assign[vv] === 0) { rem = vv; break; }
          if (rem === -1) return 'sat';
          v = rem;
        }
        this.trailLim.push(this.trail.length);
        this.enqueue(v * 2 + (this.polarity[v] === 1 ? 0 : 1), -1);
      }
    }
    return 'unknown';
  }
}
// cfg: 'brow-glucose' | 'bstart-v1' | 'brow-v1' | 'bstart-glucose'
const _encCache = new WeakMap();
function solveCDCL(P, confCap, cfg) {
  let enc = _encCache.get(P);
  if (!enc) { enc = encodeSAT(P); _encCache.set(P, enc); }
  const { nVars, clauses, rowStartEnd } = enc;
  const brow = cfg.startsWith('brow');
  const solver = new SatSolver(nVars, clauses, P.W * P.H, brow ? rowStartEnd : nVars, cfg.endsWith('glucose') ? 'glucose' : 'v1');
  const res = solver.solve(confCap);
  if (res !== 'sat') return { grid: null, conflicts: solver.conflicts };
  const g = new Int8Array(P.W * P.H);
  for (let y = 0; y < P.H; y++) for (let x = 0; x < P.W; x++) g[y * P.W + x] = solver.assign[y * P.W + x] === 1 ? FIL : EMP;
  return { grid: verify(P, g) ? g : null, conflicts: solver.conflicts };
}

// ---------- solve orchestration ----------
// Deterministic work pools calibrated locally (see builder log):
// line-solve work ~52k units/s, CDCL ~4.8k conflicts/s on the build VM.
const WORK_POOL = 450000;
const CONF_POOL = 140000;
let workUsed = 0, confUsed = 0;

function tryDfsProbe(P, g0, workCap) {
  const cap = Math.min(workCap, WORK_POOL - workUsed);
  if (cap <= 0) return null;
  const ctx = makeCtx(P);
  const r = dfsProbe(ctx, g0.slice(), cap, 0);
  workUsed += ctx.work;
  return r;
}
function tryRepair(P, g0, workCap) {
  const cap = Math.min(workCap, WORK_POOL - workUsed);
  if (cap <= 0) return null;
  const ctx = makeCtx(P);
  const r = repair(ctx, g0, cap);
  workUsed += ctx.work;
  return r;
}
function tryCDCL(P, confCap, cfg) {
  const cap = Math.min(confCap, CONF_POOL - confUsed);
  if (cap <= 0) return null;
  const r = solveCDCL(P, cap, cfg);
  confUsed += r.conflicts;
  return r.grid;
}

function solvePass1(P) {
  const ctx = makeCtx(P);
  const g0 = new Int8Array(P.W * P.H);
  const st = propagate(ctx, g0, 100000000, null, null);
  workUsed += ctx.work;
  if (st === 'solved') return { grid: g0, solved: true, g0 };
  const n = Math.max(P.W, P.H);
  if (n <= 25) {
    const r = tryDfsProbe(P, g0, 20000);
    if (r) return { grid: r, solved: true, g0 };
  } else if (n <= 32) {
    const r = tryDfsProbe(P, g0, 60000);
    if (r) return { grid: r, solved: true, g0 };
  } else if (n <= 52) {
    const r = tryDfsProbe(P, g0, 220000);
    if (r) return { grid: r, solved: true, g0 };
  } else {
    const r = tryCDCL(P, 15000, 'brow-glucose');
    if (r) return { grid: r, solved: true, g0 };
  }
  return { grid: g0, solved: false, g0 };
}
function solvePass2(P, g0) {
  const n = Math.max(P.W, P.H);
  if (n <= 52) {
    let r = tryCDCL(P, 15000, 'brow-glucose');
    if (r) return r;
    r = tryDfsProbe(P, g0, 150000);
    if (r) return r;
    r = tryRepair(P, g0, 30000);
    if (r) return r;
  } else {
    let r = tryCDCL(P, 15000, 'bstart-v1');
    if (r) return r;
    if (r) return r;
    r = tryDfsProbe(P, g0, 60000);
    if (r) return r;
    r = tryRepair(P, g0, 30000);
    if (r) return r;
  }
  return null;
}
function solvePass3(P, g0) {
  const n = Math.max(P.W, P.H);
  if (n > 52) {
    let r = tryCDCL(P, 15000, 'brow-v1');
    if (r) return r;
    r = tryCDCL(P, 15000, 'bstart-glucose');
    if (r) return r;
  } else {
    let r = tryCDCL(P, 15000, 'bstart-v1');
    if (r) return r;
  }
  return null;
}

// ---------- main ----------
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, P: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const results = new Map();
for (const { id, P } of puzzles) results.set(id, solvePass1(P));
const unsolved2 = puzzles.filter(({ id }) => !results.get(id).solved)
  .sort((a, b) => Math.max(a.P.W, a.P.H) - Math.max(b.P.W, b.P.H));
for (const { id, P } of unsolved2) {
  const r = solvePass2(P, results.get(id).g0);
  if (r) results.set(id, { grid: r, solved: true, g0: results.get(id).g0 });
}
const unsolved3 = puzzles.filter(({ id }) => !results.get(id).solved)
  .sort((a, b) => Math.max(a.P.W, a.P.H) - Math.max(b.P.W, b.P.H));
for (const { id, P } of unsolved3) {
  const r = solvePass3(P, results.get(id).g0);
  if (r) results.set(id, { grid: r, solved: true, g0: results.get(id).g0 });
}
for (const { id, P } of puzzles) {
  const r = results.get(id);
  const rows = [];
  for (let y = 0; y < P.H; y++) {
    let s = '';
    for (let x = 0; x < P.W; x++) s += r.grid[y * P.W + x] === FIL ? '#' : '.';
    rows.push(s);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), rows.join('\n') + '\n');
}
