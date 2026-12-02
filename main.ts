// Nonogram solver for make.fun nonogram-solver-01-run-20261202.
// Exact line solver (DP over block placements) + propagation, contradiction probing,
// deterministic DFS with work budgets (line solves), and a min-conflicts repair phase.
// No clock, no unseeded randomness: two runs produce byte-identical output.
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

// ---------- exact line solver ----------
// line: Int8Array cells (UNK/FIL/EMP), clue: block lengths. Writes forced cells to out.
// Returns false on contradiction. Also fills marg[] (optional): per-cell count of placements
// covering it as filled minus empty feasibility sign info: marg[c] = 1 if can be filled,
// -1 if can be empty, 0 both... we instead return two bitsets via canF/canE arrays if given.
const _fwd = new Uint8Array(80 * 90);
const _bwd = new Uint8Array(80 * 90);
const _mark = new Int32Array(90);
const _ePre = new Int32Array(90);
const _fPre = new Int32Array(90);
function solveLine(line, L, clue, out, canF, canE) {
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
    if (canE) canE[c] = ce;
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
    if (canF) canF[c] = f ? 1 : 0;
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
// propagate grid in place; dirty rows/cols given as arrays of indices or null=all.
// returns 'solved'|'stuck'|'contra'; counts work in ctx.work; stops when work>budget ('stuck').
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
      if (!solveLine(ctx.rowBuf, W, rows[y], ctx.rowOut, null, null)) return 'contra';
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
      if (!solveLine(ctx.colBuf, H, cols[x], ctx.colOut, null, null)) return 'contra';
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
function countNew(a, b) { // cells known in a but unknown in b
  let n = 0;
  for (let i = 0; i < a.length; i++) if (b[i] === UNK && a[i] !== UNK) n++;
  return n;
}

// Probing round: try every unknown cell both ways (bounded), apply deductions.
// Returns {st, bestCell, bestVal} where bestCell is a good branch candidate.
function probeRound(ctx, g, budget, maxCells) {
  const { W } = ctx.P;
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
    // both stuck: common deductions + branch score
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

// ---------- placement counting / enumeration for line branching ----------
// Count placements of clue in line consistent with known cells, capped.
const _cnt = new Float64Array(90 * 90);
function countPlacements(line, L, clue, cap) {
  const k = clue.length;
  for (let i = 0; i < L; i++) {
    _ePre[i + 1] = _ePre[i] + (line[i] === EMP ? 1 : 0);
    _fPre[i + 1] = _fPre[i] + (line[i] === FIL ? 1 : 0);
  }
  const W2 = L + 2;
  for (let i = 0; i <= L; i++) _cnt[k * W2 + i] = (_fPre[L] - _fPre[i] === 0) ? 1 : 0;
  for (let j = k - 1; j >= 0; j--) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    _cnt[base + L] = 0;
    for (let i = L - 1; i >= 0; i--) {
      let v = line[i] !== FIL ? _cnt[base + i + 1] : 0;
      const e = i + len;
      if (e <= L && _ePre[e] - _ePre[i] === 0) {
        if (j === k - 1) v += _cnt[next + e];
        else if (e < L && line[e] !== FIL) v += _cnt[next + e + 1];
      }
      _cnt[base + i] = v > cap ? cap : v;
    }
  }
  return _cnt[0];
}
// Enumerate placements (as Int8Array lines) up to cap; deterministic order (leftmost first).
function enumPlacements(line, L, clue, cap) {
  const k = clue.length;
  const out = [];
  const cur = new Int8Array(L);
  const rec = (j, i) => {
    if (out.length >= cap) return;
    if (j === k) {
      for (let t = i; t < L; t++) { if (line[t] === FIL) return; cur[t] = EMP; }
      out.push(cur.slice());
      return;
    }
    const len = clue[j];
    // remaining min length
    let rem = 0;
    for (let q = j; q < k; q++) rem += clue[q] + 1;
    rem -= 1;
    for (let s = i; s + rem <= L; s++) {
      // cells [i,s) empty
      let ok = true;
      for (let t = i; t < s; t++) if (line[t] === FIL) { ok = false; break; }
      if (!ok) break; // further s only adds more forced-empty over that FIL
      for (let t = s; t < s + len; t++) if (line[t] === EMP) { ok = false; break; }
      if (!ok) continue;
      const e = s + len;
      if (j < k - 1 && e < L && line[e] === FIL) continue;
      if (j === k - 1 && e <= L) {
        let bad = false;
        for (let t = e; t < L; t++) if (line[t] === FIL) { bad = true; break; }
        if (bad) continue;
      }
      for (let t = i; t < s; t++) cur[t] = EMP;
      for (let t = s; t < e; t++) cur[t] = FIL;
      if (j < k - 1) { if (e < L) cur[e] = EMP; rec(j + 1, e + 1); }
      else rec(j + 1, e);
      if (out.length >= cap) return;
    }
  };
  rec(0, 0);
  return out;
}
// Choose branching line: fewest placements (>1), tie-break more known cells.
function chooseLine(ctx, g) {
  const { W, H, rows, cols } = ctx.P;
  let best = null;
  const consider = (isRow, idx, line, L, clue) => {
    let unk = 0;
    for (let i = 0; i < L; i++) if (line[i] === UNK) unk++;
    if (unk === 0) return;
    const c = countPlacements(line, L, clue, 100000);
    ctx.work += 1;
    if (c <= 1) return;
    if (!best || c < best.c || (c === best.c && unk < best.unk)) best = { isRow, idx, c, unk };
  };
  for (let y = 0; y < H; y++) {
    for (let x = 0; x < W; x++) ctx.rowBuf[x] = g[y * W + x];
    consider(true, y, ctx.rowBuf, W, rows[y]);
  }
  for (let x = 0; x < W; x++) {
    for (let y = 0; y < H; y++) ctx.colBuf[y] = g[y * W + x];
    consider(false, x, ctx.colBuf, H, cols[x]);
  }
  return best;
}

// Sample a placement consistent with known cells, weighted by completion counts.
function samplePlacementC(line, L, clue, rnd, out) {
  const k = clue.length;
  countPlacements(line, L, clue, 1e15); // fills _cnt with completion counts
  const W2 = L + 2;
  out.fill(EMP);
  let j = 0, i = 0;
  while (j < k && i < L) {
    const len = clue[j], base = j * W2, next = (j + 1) * W2;
    const e = i + len;
    const wSkip = line[i] !== FIL ? _cnt[base + i + 1] : 0;
    let wTake = 0;
    if (e <= L && _ePre[e] - _ePre[i] === 0) {
      wTake = j === k - 1 ? _cnt[next + e] : (e < L && line[e] !== FIL ? _cnt[next + e + 1] : 0);
    }
    if (wTake > 0 && rnd() * (wSkip + wTake) < wTake) {
      for (let t = i; t < e; t++) out[t] = FIL;
      i = e + 1; j++;
    } else if (wSkip > 0) i++;
    else if (wTake > 0) { for (let t = i; t < e; t++) out[t] = FIL; i = e + 1; j++; }
    else break;
  }
  return out;
}

// DFS branching on whole-line placements, children ordered by perpendicular line-cost delta.
function dfsLine(ctx, g, budget, depth, rnd) {
  if (ctx.work > budget) return null;
  const st = propagate(ctx, g, budget, null, null);
  if (st === 'solved') return g;
  if (st === 'contra') return null;
  const bl = chooseLine(ctx, g);
  if (!bl) return verify(ctx.P, g) ? g : null;
  const { W, H, rows, cols } = ctx.P;
  const L = bl.isRow ? W : H;
  const clue = bl.isRow ? rows[bl.idx] : cols[bl.idx];
  const line = new Int8Array(L);
  if (bl.isRow) for (let x = 0; x < W; x++) line[x] = g[bl.idx * W + x];
  else for (let y = 0; y < H; y++) line[y] = g[y * W + bl.idx];
  // candidate placements
  let cands = [];
  if (bl.c <= 300) {
    cands = enumPlacements(line, L, clue, 300);
  } else {
    const seen = new Set();
    const pl = new Int8Array(L);
    for (let s = 0; s < 160; s++) {
      samplePlacementC(line, L, clue, rnd, pl);
      const key = pl.join(',');
      if (seen.has(key)) continue;
      seen.add(key);
      cands.push(pl.slice());
    }
    ctx.work += 160;
  }
  // score by perpendicular cost delta
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);
  const scored = [];
  for (const pl of cands) {
    let delta = 0;
    if (bl.isRow) {
      for (let x = 0; x < W; x++) {
        if (pl[x] === line[x]) continue;
        for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x];
        const before = lineCost(colBuf, H, cols[x]);
        colBuf[bl.idx] = pl[x];
        delta += lineCost(colBuf, H, cols[x]) - before;
        ctx.work += 4;
      }
    } else {
      for (let y = 0; y < H; y++) {
        if (pl[y] === line[y]) continue;
        for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x];
        const before = lineCost(rowBuf, W, rows[y]);
        rowBuf[bl.idx] = pl[y];
        delta += lineCost(rowBuf, W, rows[y]) - before;
        ctx.work += 4;
      }
    }
    scored.push({ pl, delta });
    if (ctx.work > budget) break;
  }
  scored.sort((a, b) => a.delta - b.delta);
  const branchCap = bl.c <= 300 ? scored.length : Math.min(scored.length, 24);
  for (let ci = 0; ci < branchCap; ci++) {
    const pl = scored[ci].pl;
    const t = g.slice();
    if (bl.isRow) for (let x = 0; x < W; x++) t[bl.idx * W + x] = pl[x];
    else for (let y = 0; y < H; y++) t[y * W + bl.idx] = pl[y];
    const r = dfsLine(ctx, t, budget, depth + 1, rnd);
    if (r) return r;
    if (ctx.work > budget) return null;
  }
  return null;
}

// ---------- DFS with probing ----------
function dfs(ctx, g, budget, depth) {
  if (ctx.work > budget) return null;
  let st = propagate(ctx, g, budget, null, null);
  if (st === 'solved') return g;
  if (st === 'contra') return null;
  // probing at shallow depth (full at root, limited below)
  if (depth <= 1) {
    const maxCells = depth === 0 ? Infinity : 250;
    const maxRounds = depth === 0 ? 14 : 2;
    for (let round = 0; round < maxRounds; round++) {
      const pr = probeRound(ctx, g, budget, maxCells);
      if (pr.st === 'solved') return g;
      if (pr.st === 'contra') return null;
      if (ctx.work > budget) return null;
      if (!pr.movedAny) break;
    }
  }
  // line branching: fewest placements first
  const bl = chooseLine(ctx, g);
  if (bl && bl.c <= 64) {
    const { W, H, rows, cols } = ctx.P;
    const L = bl.isRow ? W : H;
    const line = new Int8Array(L);
    if (bl.isRow) for (let x = 0; x < W; x++) line[x] = g[bl.idx * W + x];
    else for (let y = 0; y < H; y++) line[y] = g[y * W + bl.idx];
    const placements = enumPlacements(line, L, bl.isRow ? rows[bl.idx] : cols[bl.idx], 64);
    for (const pl of placements) {
      const t = g.slice();
      if (bl.isRow) for (let x = 0; x < W; x++) t[bl.idx * W + x] = pl[x];
      else for (let y = 0; y < H; y++) t[y * W + bl.idx] = pl[y];
      const r = dfs(ctx, t, budget, depth + 1);
      if (r) return r;
      if (ctx.work > budget) return null;
    }
    return null;
  }
  // fallback: cell branching on most-constrained line
  const cell = branchCell(ctx.P, g);
  if (cell < 0) return verify(ctx.P, g) ? g : null;
  for (const v of [FIL, EMP]) {
    const t = g.slice(); t[cell] = v;
    const r = dfs(ctx, t, budget, depth + 1);
    if (r) return r;
    if (ctx.work > budget) return null;
  }
  return null;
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

// ---------- repair (min-conflicts on line edit distance) ----------
// lineCost: min flips to make binary line satisfy clue, via DP.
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
// Sample a placement of clue in a line of length L (ignoring current cells), DP-guided.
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

function repair(ctx, seedGrid, budget) {
  const { W, H, rows, cols } = ctx.P;
  let seed = 2166136261 >>> 0;
  const mix = (n) => { seed ^= (n + 1) * 16777619; seed = Math.imul(seed, 16777619) >>> 0; };
  mix(W); mix(H);
  for (const c of rows) { mix(c.length); for (const v of c) mix(v); }
  for (const c of cols) { mix(c.length); for (const v of c) mix(v); }
  let rs = seed || 1;
  const rnd = () => { rs ^= rs << 13; rs ^= rs >>> 17; rs ^= rs << 5; rs >>>= 0; return rs / 4294967296; };
  const rowBuf = new Int8Array(W), colBuf = new Int8Array(H);
  const rowCost = new Int32Array(H), colCost = new Int32Array(W);
  const g = new Int8Array(W * H);
  const pl = new Int8Array(Math.max(W, H));
  const computeRow = (y) => { for (let x = 0; x < W; x++) rowBuf[x] = g[y * W + x]; return lineCost(rowBuf, W, rows[y]); };
  const computeCol = (x) => { for (let y = 0; y < H; y++) colBuf[y] = g[y * W + x]; return lineCost(colBuf, H, cols[x]); };
  const K = 20; // placements sampled per line move
  let restart = 0;
  while (ctx.work <= budget) {
    // init: sample each row placement (respecting known cells by rejection-ish: overwrite known after)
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
      // row moves
      for (let y = 0; y < H; y++) order[y] = y;
      for (let i = H - 1; i > 0; i--) { const j = (rnd() * (i + 1)) | 0; const t = order[i]; order[i] = order[j]; order[j] = t; }
      for (let oi = 0; oi < H; oi++) {
        const y = order[oi];
        if (rowCost[y] === 0 && rnd() < 0.7) continue;
        // current row cells saved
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
      // column moves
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
      // cell-flip polish on violated rows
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

// ---------- solve one puzzle ----------
function makeRnd(P, salt) {
  let seed = 2166136261 >>> 0;
  const mix = (n) => { seed ^= (n + 1) * 16777619; seed = Math.imul(seed, 16777619) >>> 0; };
  mix(P.W); mix(P.H); mix(salt);
  for (const c of P.rows) { mix(c.length); for (const v of c) mix(v); }
  for (const c of P.cols) { mix(c.length); for (const v of c) mix(v); }
  let rs = seed || 1;
  return () => { rs ^= rs << 13; rs ^= rs >>> 17; rs ^= rs << 5; rs >>>= 0; return rs / 4294967296; };
}

function solvePuzzle(P, budget) {
  const ctx = makeCtx(P);
  const g0 = new Int8Array(P.W * P.H);
  const st = propagate(ctx, g0, budget, null, null);
  if (st === 'solved') return { grid: g0, solved: true, work: ctx.work };
  const n = Math.max(P.W, P.H);
  if (n < 40) {
    const r = dfs(ctx, g0.slice(), budget, 0);
    if (r) return { grid: r, solved: true, work: ctx.work };
    const rep = repair(ctx, g0, budget);
    if (rep) return { grid: rep, solved: true, work: ctx.work };
    return { grid: g0, solved: false, work: ctx.work };
  }
  // Phase A: probing DFS (solves most 40-50 puzzles)
  const sliceA = Math.min(budget, ctx.work + Math.floor(budget * (n <= 52 ? 0.65 : 0.25)));
  const ra = dfs(ctx, g0.slice(), sliceA, 0);
  if (ra) return { grid: ra, solved: true, work: ctx.work };
  // Phase B: line-placement DFS restarts interleaved with repair
  let salt = 0;
  while (ctx.work <= budget && salt <= 6) {
    const slice = Math.min(budget, ctx.work + Math.floor(budget * 0.25));
    const r = dfsLine(ctx, g0.slice(), slice, 0, makeRnd(P, salt));
    if (r) return { grid: r, solved: true, work: ctx.work };
    if (ctx.work > budget) break;
    const rep = repair(ctx, g0, Math.min(budget, ctx.work + Math.floor(budget * 0.15)));
    if (rep) return { grid: rep, solved: true, work: ctx.work };
    salt++;
  }
  // Phase C: probing DFS with whatever remains
  const rc = dfs(ctx, g0.slice(), budget, 0);
  if (rc) return { grid: rc, solved: true, work: ctx.work };
  return { grid: g0, solved: false, work: ctx.work };
}

// ---------- main ----------
// Budgets in line-solve work units, calibrated locally (see builder log).
const BUDGETS = { small: 30000, med: 80000, large: 250000, xlarge: 220000 };
function budgetFor(P) {
  const n = Math.max(P.W, P.H);
  if (n <= 25) return BUDGETS.small;
  if (n <= 32) return BUDGETS.med;
  if (n <= 52) return BUDGETS.large;
  return BUDGETS.xlarge;
}
const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, P: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
const results = new Map();
// pass 1: per-size budget
for (const { id, P } of puzzles) {
  const r = solvePuzzle(P, budgetFor(P));
  results.set(id, r);
}
// pass 2: unsolved get a second, larger budget (fresh solve)
for (const { id, P } of puzzles) {
  if (results.get(id).solved) continue;
  const r = solvePuzzle(P, Math.floor(budgetFor(P) * 1.6));
  if (r.solved) results.set(id, r);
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
