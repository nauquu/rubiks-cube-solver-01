// Rubik's Cube solver v3: two-phase search, six views, phased node budget.
// Make.Fun competition rubiks-cube-solver-01-run-20261206.
//
// What changed versus the second entry: the phase-2 lower bound gained two
// exact 4-corner x 4-UD-edge BFS tables (one per layer), which reorders the
// collected G1 states by a much tighter lb = d1 + bound; and the budget is
// spent by a phased pipeline instead of a starved round-robin: a cheap
// d1<=11 screen over all six views, complete d1<=12 collections for cubes
// still at 20+, ranked d1=13 collections worst-cube-first, then the older
// escalation ladder and one-move pre-moves as mop-up. The cube is attacked
// from six views: the three orthogonal axes, each on the cube and on its
// inverse (the inverse has a different two-phase split, so it finds
// solutions the plain views cannot). A shared NODE budget (never the wall
// clock) keeps two runs byte-identical.
//
// Coordinates and pruning follow the classic Kociemba layout: phase 1 over
// twist (2187), flip (2048) and slice (495) with three pairwise BFS pruning
// tables; phase 2 over corner permutation (40320), UD-edge permutation
// (40320) and slice permutation (24) with two pairwise tables. All tables
// are built by BFS at startup; nothing is stored in the repository.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACE_NAMES = 'URFDLB';
const MOVE_LABEL = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];

// The six face turns as cubie permutations, the contract fixed by the kit's
// checker (program/scorer/checker/cube.mjs). cp/co: 8 corners, ep/eo: 12
// edges. A state S followed by move M composes as cp'[i] = S.cp[M.cp[i]],
// co'[i] = (S.co[M.cp[i]] + M.co[i]) mod 3, and likewise for edges.
const BASE_TURNS = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet slots of every cubie position, read off the net drawn in the
// kit's cube.mjs header. Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB;
// edges UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const CORNER_SLOTS = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const CORNER_HOME = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_SLOTS = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const EDGE_HOME = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const POW2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];

function choose(n, k) {
  if (k < 0 || k > n || n < 0) return 0;
  return FACT[n] / (FACT[k] * FACT[n - k]);
}

function solvedCubie() {
  return {
    cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0],
    ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  };
}

// State A followed by state B, as one state.
function composeState(A, B) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 half-turn-metric moves, index face*3 + power (0 quarter, 1 half,
// 2 prime), built by composing each face turn with itself.
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let acc = solvedCubie();
  for (let p = 0; p < 3; p++) { acc = composeState(acc, BASE_TURNS[f]); MOVES.push(acc); }
}
// The 10 moves that never leave G1, with their faces.
const G1_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1_FACES = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];
// Inverse of a move index: same face, quarter <-> prime, half stays.
const INV_POW = [2, 1, 0];
function invertMove(m) { return ((m / 3) | 0) * 3 + INV_POW[m % 3]; }
function invertSequence(seq) {
  const out = new Array(seq.length);
  for (let i = 0; i < seq.length; i++) out[i] = invertMove(seq[seq.length - 1 - i]);
  return out;
}

// The inverse cubie state: composeState(S, invertCubie(S)) is the identity.
function invertCubie(S) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) cp[S.cp[i]] = i;
  for (let i = 0; i < 8; i++) co[i] = (3 - S.co[cp[i]]) % 3;
  for (let i = 0; i < 12; i++) ep[S.ep[i]] = i;
  for (let i = 0; i < 12; i++) eo[i] = S.eo[ep[i]];
  return { cp, co, ep, eo };
}

// One move applied to a state (the state after making that move).
function applyMove(S, m) {
  return composeState(S, MOVES[m]);
}

// Does this move sequence, applied to cubie S, solve the cube?
function sequenceSolves(S, seq) {
  let cur = S;
  for (const m of seq) cur = composeState(cur, MOVES[m]);
  for (let i = 0; i < 8; i++) if (cur.cp[i] !== i || cur.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (cur.ep[i] !== i || cur.eo[i] !== 0) return false;
  return true;
}

// Merge adjacent turns of the same face (R R' cancels, U U2 becomes U').
// Only ever shortens a sequence and always keeps it equivalent.
const QUARTERS = [1, 2, 3];
function mergeCleanup(seq) {
  let cur = seq.slice();
  for (;;) {
    const out = [];
    let merged = false;
    for (const m of cur) {
      const top = out.length - 1;
      if (top >= 0 && ((out[top] / 3) | 0) === ((m / 3) | 0)) {
        const q = (QUARTERS[out[top] % 3] + QUARTERS[m % 3]) % 4;
        if (q === 0) out.pop();
        else out[top] = ((m / 3) | 0) * 3 + (q - 1);
        merged = true;
      } else out.push(m);
    }
    cur = out;
    if (!merged) return cur;
  }
}

// ---------- facelets <-> cubie ----------
function cubieFromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACE_NAMES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const usedC = new Array(8).fill(false);
  const usedE = new Array(12).fill(false);
  for (let i = 0; i < 8; i++) {
    const slots = CORNER_SLOTS[i];
    let ori = 0;
    while (ori < 3 && s[slots[ori]] !== 'U' && s[slots[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const want = s[slots[ori]] + s[slots[(ori + 1) % 3]] + s[slots[(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) if (CORNER_HOME[k] === want) { j = k; break; }
    if (j < 0 || usedC[j]) return null;
    usedC[j] = true;
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const slots = EDGE_SLOTS[i];
    const pair = s[slots[0]] + s[slots[1]];
    const flip = s[slots[1]] + s[slots[0]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      if (EDGE_HOME[k] === pair) { j = k; o = 0; break; }
      if (EDGE_HOME[k] === flip) { j = k; o = 1; break; }
    }
    if (j < 0 || usedE[j]) return null;
    usedE[j] = true;
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

function cubieToFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACE_NAMES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_SLOTS[i][(n + c.co[i]) % 3]] = CORNER_HOME[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_SLOTS[i][(n + c.eo[i]) % 2]] = EDGE_HOME[c.ep[i]][n];
  return out.join('');
}

// ---------- coordinates ----------
// twist: corner orientation packed in base 3 over the first 7 corners.
function twistCoord(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i];
  return t;
}
function twistToCo(t) {
  const co = new Array(8).fill(0);
  let sum = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; sum += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (sum % 3)) % 3;
  return co;
}
// flip: edge orientation packed in binary over the first 11 edges.
function flipCoord(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] * POW2[10 - i];
  return f;
}
function flipToEo(f) {
  const eo = new Array(12).fill(0);
  let sum = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; sum += eo[i]; f = (f / 2) | 0; }
  eo[11] = sum % 2;
  return eo;
}
// slice: which 4 of the 12 edge slots hold the E-slice edges, ranked so the
// solved arrangement (slots 8..11) is coordinate 0.
function sliceRankOfPositions(pos) {
  return 494 - (choose(pos[0], 1) + choose(pos[1], 2) + choose(pos[2], 3) + choose(pos[3], 4));
}
function sliceCoord(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return sliceRankOfPositions(pos);
}
function sliceCoordOfFlags(flags) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (flags[i]) pos.push(i);
  return sliceRankOfPositions(pos);
}
function sliceFlagsOf(s) {
  const flags = new Array(12).fill(false);
  let rem = 494 - s;
  let p = 11;
  while (choose(p, 4) > rem) p--;
  rem -= choose(p, 4);
  flags[p] = true;
  p -= 1;
  while (choose(p, 3) > rem) p--;
  rem -= choose(p, 3);
  flags[p] = true;
  p -= 1;
  while (choose(p, 2) > rem) p--;
  rem -= choose(p, 2);
  flags[p] = true;
  p -= 1;
  while (choose(p, 1) > rem) p--;
  flags[p] = true;
  return flags;
}
// Permutation rank (Lehmer code); the identity permutation ranks 0.
function permRank(p) {
  let rank = 0;
  for (let i = 0; i < p.length - 1; i++) {
    let smaller = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) smaller++;
    rank += smaller * FACT[p.length - 1 - i];
  }
  return rank;
}
function permUnrank(rank, n) {
  const p = new Array(n);
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let q = (rank / f) | 0;
    rank %= f;
    for (let j = 0; j < n; j++) {
      if (used[j]) continue;
      if (q === 0) { p[i] = j; used[j] = true; break; }
      q--;
    }
  }
  return p;
}

// ---------- move tables and pruning tables (built at startup) ----------
let twistTab;
let flipTab;
let sliceTab;
let cpTab2;
let epTab2;
let spTab2;
let prunTwistFlip;
let prunSliceTwist;
let prunSliceFlip;
let prunCpSlice;
let prunEpSlice;

function buildMoveTables() {
  twistTab = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = twistToCo(t);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const next = new Array(8);
      for (let i = 0; i < 8; i++) next[i] = (co[M.cp[i]] + M.co[i]) % 3;
      twistTab[t * 18 + m] = twistCoord(next);
    }
  }
  flipTab = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = flipToEo(f);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const next = new Array(12);
      for (let i = 0; i < 12; i++) next[i] = (eo[M.ep[i]] + M.eo[i]) % 2;
      flipTab[f * 18 + m] = flipCoord(next);
    }
  }
  sliceTab = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const flags = sliceFlagsOf(s);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const next = new Array(12);
      for (let i = 0; i < 12; i++) next[i] = flags[M.ep[i]];
      sliceTab[s * 18 + m] = sliceCoordOfFlags(next);
    }
  }
  cpTab2 = new Uint16Array(40320 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = permUnrank(c, 8);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1_MOVES[mi]];
      const next = new Array(8);
      for (let i = 0; i < 8; i++) next[i] = cp[M.cp[i]];
      cpTab2[c * 10 + mi] = permRank(next);
    }
  }
  epTab2 = new Uint16Array(40320 * 10);
  for (let e = 0; e < 40320; e++) {
    const ep = permUnrank(e, 8);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1_MOVES[mi]];
      const next = new Array(8);
      for (let i = 0; i < 8; i++) next[i] = ep[M.ep[i]];
      epTab2[e * 10 + mi] = permRank(next);
    }
  }
  spTab2 = new Uint8Array(24 * 10);
  for (let s = 0; s < 24; s++) {
    const sp = permUnrank(s, 4);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1_MOVES[mi]];
      const next = new Array(4);
      for (let i = 0; i < 4; i++) next[i] = sp[M.ep[i + 8] - 8];
      spTab2[s * 10 + mi] = permRank(next);
    }
  }
}

// Breadth-first exact distances for a pair of coordinates moved together.
// The pair distance is an admissible lower bound for the joint coordinate.
function bfsPair(sizeA, sizeB, tabA, tabB, nMoves, startIdx) {
  const size = sizeA * sizeB;
  const dist = new Uint8Array(size).fill(255);
  const queue = new Int32Array(size);
  const start = startIdx === undefined ? 0 : startIdx;
  dist[start] = 0;
  queue[0] = start;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const idx = queue[head++];
    const d = dist[idx];
    const a = (idx / sizeB) | 0;
    const b = idx - a * sizeB;
    const rowA = a * nMoves;
    const rowB = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nidx = tabA[rowA + m] * sizeB + tabB[rowB + m];
      if (dist[nidx] === 255) { dist[nidx] = d + 1; queue[tail++] = nidx; }
    }
  }
  return dist;
}


// Placement rank of 4 tracked cubies (ids base..base+3) inside a permutation
// array P (P[i] = cubie at position i): combination rank of their positions
// times 24 plus the permutation rank of their order. Range 0..1679.
function placementRank(P, base) {
  const pos = [];
  const ord = [];
  for (let i = 0; i < P.length; i++) {
    const v = P[i] - base;
    if (v >= 0 && v < 4) { pos.push(i); ord.push(v); }
  }
  const comb = choose(pos[0], 1) + choose(pos[1], 2) + choose(pos[2], 3) + choose(pos[3], 4);
  return comb * 24 + permRank(ord);
}
function placementUnrank(rank, n, base) {
  let comb = (rank / 24) | 0;
  const pr = rank % 24;
  const pos = [];
  let rem = comb;
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (choose(p + 1, k) <= rem) p++;
    pos.unshift(p);
    rem -= choose(p, k);
  }
  const ord = permUnrank(pr, 4);
  const P = new Array(n).fill(-1);
  for (let j = 0; j < 4; j++) P[pos[j]] = base + ord[j];
  let nxt = base === 0 ? 4 : 0;
  for (let i = 0; i < n; i++) if (P[i] === -1) { P[i] = nxt; nxt++; }
  return P;
}

let c4TabU; let e4TabU; let c4TabD; let e4TabD;
let prun44U; let prun44D;
function build44Tables() {
  const mk = (base, isCorner) => {
    const tab = new Uint16Array(1680 * 10);
    for (let c = 0; c < 1680; c++) {
      const P = placementUnrank(c, 8, base);
      for (let mi = 0; mi < 10; mi++) {
        const M = MOVES[G1_MOVES[mi]];
        const src = isCorner ? M.cp : M.ep;
        const next = new Array(8);
        for (let i = 0; i < 8; i++) next[i] = P[src[i]];
        tab[c * 10 + mi] = placementRank(next, base);
      }
    }
    return tab;
  };
  c4TabU = mk(0, true); e4TabU = mk(0, false);
  c4TabD = mk(4, true); e4TabD = mk(4, false);
}
function c4e4Of(cpArr, ep8Arr) {
  return [placementRank(cpArr, 0), placementRank(ep8Arr, 0), placementRank(cpArr, 4), placementRank(ep8Arr, 4)];
}
function phase2Bound44(cp, ep, sp, q) {
  let h = phase2Bound(cp, ep, sp);
  const a = prun44U[q[0] * 1680 + q[1]];
  if (a > h) h = a;
  const b = prun44D[q[2] * 1680 + q[3]];
  if (b > h) h = b;
  return h;
}

function buildPruningTables() {
  prunTwistFlip = bfsPair(2187, 2048, twistTab, flipTab, 18);
  prunSliceTwist = bfsPair(495, 2187, sliceTab, twistTab, 18);
  prunSliceFlip = bfsPair(495, 2048, sliceTab, flipTab, 18);
  prunCpSlice = bfsPair(40320, 24, cpTab2, spTab2, 10);
  prunEpSlice = bfsPair(40320, 24, epTab2, spTab2, 10);
  build44Tables();
  prun44U = bfsPair(1680, 1680, c4TabU, e4TabU, 10);
  prun44D = bfsPair(1680, 1680, c4TabD, e4TabD, 10, 1656 * 1680 + 1656);
}

function phase1Bound(tw, fl, sl) {
  let h = prunTwistFlip[tw * 2048 + fl];
  const a = prunSliceTwist[sl * 2187 + tw];
  if (a > h) h = a;
  const b = prunSliceFlip[sl * 2048 + fl];
  if (b > h) h = b;
  return h;
}
function phase2Bound(cp, ep, sp) {
  const a = prunCpSlice[cp * 24 + sp];
  const b = prunEpSlice[ep * 24 + sp];
  return a > b ? a : b;
}

// ---------- whole-cube rotations ----------
// Facelet positions and normals in 3D, from the net in the kit's cube.mjs:
// U row 0 borders B and row 2 borders F; R column 0 borders F; D row 0
// borders F; L column 0 borders B; B column 0 borders R.
function faceletGeometry() {
  const pos = new Array(54);
  const nor = new Array(54);
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const i = f * 9 + r * 3 + c;
        if (f === 0) { pos[i] = [c - 1, 1, r - 1]; nor[i] = [0, 1, 0]; }
        else if (f === 1) { pos[i] = [1, 1 - r, 1 - c]; nor[i] = [1, 0, 0]; }
        else if (f === 2) { pos[i] = [c - 1, 1 - r, 1]; nor[i] = [0, 0, 1]; }
        else if (f === 3) { pos[i] = [c - 1, -1, 1 - r]; nor[i] = [0, -1, 0]; }
        else if (f === 4) { pos[i] = [-1, 1 - r, c - 1]; nor[i] = [-1, 0, 0]; }
        else { pos[i] = [1 - c, 1 - r, -1]; nor[i] = [0, 0, -1]; }
      }
    }
  }
  return { pos, nor };
}

// A rotation given by a 3x3 matrix: perm[p] is where the sticker at p lands,
// invFace[g] is the original face that a turn of face g in the rotated frame
// refers back to.
function makeRotation(mx) {
  const { pos, nor } = faceletGeometry();
  const key = (p, n) => p[0] + ',' + p[1] + ',' + p[2] + '|' + n[0] + ',' + n[1] + ',' + n[2];
  const index = new Map();
  for (let i = 0; i < 54; i++) index.set(key(pos[i], nor[i]), i);
  const rot = (v) => [
    mx[0][0] * v[0] + mx[0][1] * v[1] + mx[0][2] * v[2],
    mx[1][0] * v[0] + mx[1][1] * v[1] + mx[1][2] * v[2],
    mx[2][0] * v[0] + mx[2][1] * v[1] + mx[2][2] * v[2],
  ];
  const perm = new Array(54);
  for (let p = 0; p < 54; p++) perm[p] = index.get(key(rot(pos[p]), rot(nor[p])));
  const invPerm = new Array(54);
  for (let p = 0; p < 54; p++) invPerm[perm[p]] = p;
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) faceMap[f] = (perm[f * 9 + 4] / 9) | 0;
  const invFace = new Array(6);
  for (let f = 0; f < 6; f++) invFace[faceMap[f]] = f;
  return { perm, invPerm, faceMap, invFace };
}

const ROTATIONS = [
  makeRotation([[1, 0, 0], [0, 1, 0], [0, 0, 1]]),      // U stays up
  makeRotation([[1, 0, 0], [0, 0, 1], [0, -1, 0]]),     // F becomes up
  makeRotation([[0, -1, 0], [1, 0, 0], [0, 0, 1]]),    // R becomes up
];

// The same cube seen in a rotated frame: sticker colours are renamed by the
// face map so the rotated string is again a legal facelet string whose
// centres read U, R, F, D, L, B.
function rotatedFacelets(s, ax) {
  const R = ROTATIONS[ax];
  const out = new Array(54);
  for (let p = 0; p < 54; p++) {
    const ch = s[R.invPerm[p]];
    out[p] = FACE_NAMES[R.faceMap[FACE_NAMES.indexOf(ch)]];
  }
  return out.join('');
}
function rotatedCubie(cubie, ax) {
  if (ax === 0) return cubie;
  return cubieFromFacelets(rotatedFacelets(cubieToFacelets(cubie), ax));
}
// Moves made in the rotated frame, named back in the original frame.
function unrotateMoves(seq, ax) {
  if (ax === 0) return seq.slice();
  const inv = ROTATIONS[ax].invFace;
  return seq.map((m) => inv[(m / 3) | 0] * 3 + (m % 3));
}

// ---------- search ----------
// One shared node counter and one absolute node limit per search call; the
// limit is what makes runs deterministic (never the wall clock).
let nodes = 0;
let nodeLimit = 0;
let searchState = 0; // 0 searching, 1 solution recorded, 2 budget exhausted
let foundSeq = null;
let curTargetL = 0;
let curD1 = 0;
let curView = null;
let curMemo2 = new Map();
const MEMO2_CAP = 1000000;
let curInitCp = null;
let curInitEp = null;
const path1 = new Int32Array(48);
const path2 = new Int32Array(48);
const qStack = [];
for (let i = 0; i < 64; i++) qStack.push(new Array(4));
const rpCp = new Array(8);
const rpEp = new Array(12);
const rpCp2 = new Array(8);
const rpEp2 = new Array(12);
const rpEp8 = new Array(8);
const rpSp4 = new Array(4);

// Phase-2 coordinates of the state reached by path1[0..d) from the current
// view's initial cubie, or null when that state is not in G1.
function phase2CoordsAt(d) {
  for (let i = 0; i < 8; i++) rpCp[i] = curInitCp[i];
  for (let i = 0; i < 12; i++) rpEp[i] = curInitEp[i];
  for (let k = 0; k < d; k++) {
    const M = MOVES[path1[k]];
    for (let i = 0; i < 8; i++) rpCp2[i] = rpCp[M.cp[i]];
    for (let i = 0; i < 12; i++) rpEp2[i] = rpEp[M.ep[i]];
    for (let i = 0; i < 8; i++) rpCp[i] = rpCp2[i];
    for (let i = 0; i < 12; i++) rpEp[i] = rpEp2[i];
  }
  for (let i = 0; i < 8; i++) if (rpEp[i] >= 8) return null;
  for (let i = 8; i < 12; i++) if (rpEp[i] < 8) return null;
  for (let i = 0; i < 8; i++) rpEp8[i] = rpEp[i];
  for (let i = 0; i < 4; i++) rpSp4[i] = rpEp[i + 8] - 8;
  return [permRank(rpCp), permRank(rpEp8), permRank(rpSp4)];
}

// Depth-bounded DFS inside G1 with the pairwise bound. Returns true when
// the search must stop (solution recorded in foundSeq, or budget out).
function dfs2(cp, ep, sp, q, d, limit, lastFace) {
  nodes++;
  if (nodes >= nodeLimit) { searchState = 2; return true; }
  if (cp === 0 && ep === 0 && sp === 0) {
    foundSeq = [];
    for (let i = 0; i < curD1; i++) foundSeq.push(path1[i]);
    for (let i = 0; i < d; i++) foundSeq.push(path2[i]);
    searchState = 1;
    return true;
  }
  if (d === limit) return false;
  const rem = limit - d;
  if (phase2Bound44(cp, ep, sp, q) > rem) return false;
  // Failure memo: if this exact G1 state was already proven to need more
  // than rem moves, prune at once. IDA* deepening re-enters the same
  // subtrees at every limit step and across target lengths; the memo makes
  // each repeated visit nearly free.
  const key = (cp * 40320 + ep) * 24 + sp;
  const failedAt = curMemo2.get(key);
  if (failedAt !== undefined && failedAt >= rem) return false;
  for (let mi = 0; mi < 10; mi++) {
    const f = G1_FACES[mi];
    if (f === lastFace) continue;
    if (lastFace >= 0 && lastFace < 3 && f === lastFace + 3) continue;
    path2[d] = G1_MOVES[mi];
    const qc = qStack[d + 1];
    qc[0] = c4TabU[q[0] * 10 + mi]; qc[1] = e4TabU[q[1] * 10 + mi];
    qc[2] = c4TabD[q[2] * 10 + mi]; qc[3] = e4TabD[q[3] * 10 + mi];
    if (dfs2(cpTab2[cp * 10 + mi], epTab2[ep * 10 + mi], spTab2[sp * 10 + mi], qc, d + 1, limit, f)) return true;
  }
  if (searchState === 0 && curMemo2.size < MEMO2_CAP) curMemo2.set(key, rem);
  return false;
}

// Phase-1 DFS for a fixed total target L. Every G1 state met on the walk is
// handed to dfs2 with the remaining moves; a per-view memo remembers G1
// states already shown to have no phase-2 finish within a given remainder,
// which are then skipped when met again through another path.
function dfs1(tw, fl, sl, d, lastFace) {
  nodes++;
  if (nodes >= nodeLimit) { searchState = 2; return true; }
  if (tw === 0 && fl === 0 && sl === 0) {
    const coords = phase2CoordsAt(d);
    if (coords !== null) {
      const cp = coords[0];
      const ep = coords[1];
      const sp = coords[2];
      const rem = curTargetL - d;
      const q = c4e4Of(rpCp, rpEp8);
      if (phase2Bound44(cp, ep, sp, q) <= rem) {
        const key = (cp * 40320 + ep) * 24 + sp;
        const failedAt = curView.memo.get(key);
        if (failedAt === undefined || failedAt < rem) {
          curD1 = d;
          const stop = dfs2(cp, ep, sp, q, 0, rem, -1);
          if (searchState === 0 && curView.memo.size < 4000000) curView.memo.set(key, rem);
          if (stop) return true;
        }
      }
    }
  }
  if (d === curTargetL) return false;
  if (d + phase1Bound(tw, fl, sl) > curTargetL) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && lastFace < 3 && f === lastFace + 3) continue;
    path1[d] = m;
    if (dfs1(twistTab[tw * 18 + m], flipTab[fl * 18 + m], sliceTab[sl * 18 + m], d + 1, f)) return true;
  }
  return false;
}

// Turn a recorded view-frame solution into an accepted original-frame one:
// map back, merge adjacent same-face turns, and verify on the real cubie
// before trusting it. Only a verified, shorter solution is kept.
function acceptFound(cube, view) {
  const orig = view.mapBack(foundSeq);
  const cleaned = mergeCleanup(orig);
  if (cleaned.length < cube.len && sequenceSolves(cube.cubie, cleaned)) {
    cube.moves = cleaned;
    cube.len = cleaned.length;
    return true;
  }
  return false;
}

// One total-length search on one view. 'found': a better solution was
// recorded. 'exhausted': the whole tree for this (view, L) was walked, so
// this view has no solution of total length <= L. 'aborted': budget out (or
// a found sequence failed verification, which claims no proof either way).
function searchView(cube, view, L, cap) {
  curView = view;
  curTargetL = L;
  curInitCp = view.state.cp;
  curInitEp = view.state.ep;
  nodeLimit = nodes + cap;
  searchState = 0;
  foundSeq = null;
  dfs1(view.tw, view.fl, view.sl, 0, -1);
  if (searchState === 1 && foundSeq !== null) {
    return acceptFound(cube, view) ? 'found' : 'aborted';
  }
  return searchState === 2 ? 'aborted' : 'exhausted';
}

// ---------- first solution: enumerate G1 states once, try best first ----
let g1map = new Map();

function collectDfs(tw, fl, sl, d, limit, lastFace) {
  nodes++;
  if (nodes >= nodeLimit) { searchState = 2; return true; }
  if (tw === 0 && fl === 0 && sl === 0) {
    const coords = phase2CoordsAt(d);
    if (coords !== null) {
      const key = (coords[0] * 40320 + coords[1]) * 24 + coords[2];
      const prev = g1map.get(key);
      if (prev === undefined || d < prev.d1) {
        g1map.set(key, { d1: d, cp: coords[0], ep: coords[1], sp: coords[2], q: c4e4Of(rpCp, rpEp8), path: Array.from(path1.slice(0, d)) });
      }
    }
  }
  if (d === limit) return false;
  if (d + phase1Bound(tw, fl, sl) > limit) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && lastFace < 3 && f === lastFace + 3) continue;
    path1[d] = m;
    if (collectDfs(twistTab[tw * 18 + m], flipTab[fl * 18 + m], sliceTab[sl * 18 + m], d + 1, limit, f)) return true;
  }
  return false;
}

// Try collected G1 states in lb order, looking for a solution with total
// length <= targetTotal (and always strictly better than the cube's current
// best). Keeps going after an improvement: limits tighten as cube.len drops,
// and the loop stops when the smallest remaining lb can no longer improve.
// Returns true if any improvement was accepted.
function tryCollected(cube, view, states, targetTotal, cap) {
  nodeLimit = nodes + cap;
  searchState = 0;
  foundSeq = null;
  if (view.memo2 === null) view.memo2 = new Map();
  curMemo2 = view.memo2;
  let improved = false;
  for (const st of states) {
    if (searchState === 2) break;
    const ceil = cube.len === Infinity ? targetTotal : Math.min(targetTotal, cube.len - 1);
    if (st.lb > ceil) break;
    const h2 = st.lb - st.d1;
    const limit = ceil - st.d1;
    if (h2 > limit || limit < 0) continue;
    curD1 = st.d1;
    for (let i = 0; i < st.d1; i++) path1[i] = st.path[i];
    // Deepen the phase-2 limit from the bound upward: a single call at the
    // maximum limit would dive depth-first and return a needlessly long
    // finish, while deepening returns this state's shortest finish first.
    for (let lim = h2; lim <= limit; lim++) {
      dfs2(st.cp, st.ep, st.sp, st.q, 0, lim, -1);
      if (searchState === 1 && foundSeq !== null) {
        if (acceptFound(cube, view)) improved = true;
        searchState = 0;
        foundSeq = null;
        break;
      }
      if (searchState === 2) break;
    }
  }
  return improved;
}

// Collect the G1 states of one view up to phase-1 depth d1max and return
// them sorted by lb = d1 + phase2Bound. Cached on the view: the same list
// serves every target length tried later for that view.
function collectStates(view, d1max, cap) {
  if (view.cache && view.cache.d1max >= d1max) return view.cache;
  curInitCp = view.state.cp;
  curInitEp = view.state.ep;
  g1map = new Map();
  nodeLimit = nodes + cap;
  searchState = 0;
  collectDfs(view.tw, view.fl, view.sl, 0, d1max, -1);
  const arr = [];
  for (const st of g1map.values()) arr.push({ d1: st.d1, cp: st.cp, ep: st.ep, sp: st.sp, q: st.q, path: st.path, lb: st.d1 + phase2Bound44(st.cp, st.ep, st.sp, st.q) });
  arr.sort((a, b) => a.lb - b.lb);
  const entry = { d1max, states: arr, aborted: searchState === 2 };
  if (!entry.aborted) view.cache = entry;
  return entry;
}

function firstSolution(cube) {
  const view = cube.views[0];
  for (const d1max of [11, 12]) {
    const col = collectStates(view, d1max, COLLECT_CAP);
    tryCollected(cube, view, col.states, 24, TRY_CAP);
    if (cube.len <= 19) return true;
    if (col.aborted) break;
  }
  if (cube.len === Infinity) {
    // Should not happen for these scrambles, but never leave a cube
    // unanswered: try the remaining views' collections as well.
    for (let vi = 1; vi < cube.views.length && cube.len === Infinity; vi++) {
      const v = cube.views[vi];
      const col = collectStates(v, 11, COLLECT_CAP);
      tryCollected(cube, v, col.states, 24, TRY_CAP);
    }
  }
  return cube.len !== Infinity;
}

// ---------- views ----------
function makeView(state, mapBack) {
  const tw = twistCoord(state.co);
  const fl = flipCoord(state.eo);
  const sl = sliceCoord(state.ep);
  return { state, mapBack, tw, fl, sl, floorL: phase1Bound(tw, fl, sl), memo: new Map(), memo2: null, cache: null };
}

// Six views of one cube: three axes, each plain and inverted.
function buildViews(cube) {
  const views = [];
  for (let ax = 0; ax < 3; ax++) {
    const rc = rotatedCubie(cube.cubie, ax);
    views.push(makeView(rc, (seq) => unrotateMoves(seq, ax)));
    const ic = invertCubie(rc);
    views.push(makeView(ic, (seq) => unrotateMoves(invertSequence(seq), ax)));
  }
  return views;
}

// Two views of the cube after one pre-move: plain and inverted.
function premoveViews(cube, pre) {
  const moved = applyMove(cube.cubie, pre);
  return [
    makeView(moved, (seq) => [pre, ...seq]),
    makeView(invertCubie(moved), (seq) => [pre, ...invertSequence(seq)]),
  ];
}
const PREMOVES = [3, 5, 12, 14, 6, 8, 15, 17]; // R, R', L, L', F, F', B, B'

// ---------- improvement ----------
// Sweep (total L, view) pairs upward from each view's proven floor, then, for
// cubes still at 18+, one pre-move round. Returns true when the cube's best
// solution got shorter.
function attemptImprove(cube) {
  const before = cube.len;
  const T = cube.len - 1;
  // Escalation ladder: each failed attempt on this cube collects one level
  // deeper next time (cached per view), so retries never repeat the same
  // work — the dfs2 failure memo makes re-tries cheap as well.
  const deepen = cube.deepen || 0;
  const d1max = Math.max(10, Math.min(13, T - 6 + deepen));
  let anyImprovement = false;
  for (const view of cube.views) {
    const col = collectStates(view, d1max, COLLECT_CAP);
    if (tryCollected(cube, view, col.states, T, ATTEMPT_CAP)) { anyImprovement = true; break; }
  }
  if (!anyImprovement) cube.deepen = deepen + 1;
  // Pre-moves outside G1 for cubes still at 18+: solve (premove + cube)
  // with target len-2, so any find improves by at least one net move.
  if (cube.len >= 18 && cube.premoveTriedAt !== cube.len) {
    cube.premoveTriedAt = cube.len;
    const T2 = cube.len - 2;
    const d1max2 = Math.max(10, Math.min(12, T2 - 6));
    for (const pre of PREMOVES) {
      for (const pv of premoveViews(cube, pre)) {
        const col = collectStates(pv, d1max2, PREMOVE_CAP);
        if (tryCollected(cube, pv, col.states, T2, PREMOVE_CAP)) return true;
      }
    }
  }
  return cube.len < before;
}

// ---------- budgets (node counts, calibrated on the practice set) ----------
const TOTAL_NODES = 360000000;
const COLLECT_CAP = 6000000;
const TRY_CAP = 8000000;
const PHASE_A_CAP = 2000000;
const ATTEMPT_CAP = 15000000;
const ROUND_CAP = 70000000;
const PREMOVE_CAP = 1500000;
const STOP_LEN = 14;

function runSolver(cubes, totalBudget) {
  const budgetEnd = nodes + totalBudget;
  for (const cube of cubes) {
    cube.views = buildViews(cube);
    firstSolution(cube);
  }
  const byWorst = (a, b) => (b.len - a.len) || (a.id < b.id ? -1 : 1);
  // Phase B: cheap screen - complete d1<=11 collections in every view,
  // try target len-1 in lb order. Catches states the old starved caps
  // never surfaced (the tighter bound reorders the try list).
  for (const cube of [...cubes].sort(byWorst)) {
    if (nodes > budgetEnd - 2000000) break;
    if (cube.len === Infinity || cube.len <= STOP_LEN) continue;
    for (const view of cube.views) {
      const col = collectStates(view, 11, 3000000);
      tryCollected(cube, view, col.states, cube.len - 1, 20000000);
      if (nodes > budgetEnd - 2000000) break;
    }
  }
  // Phase C: complete d1<=12 collections for cubes still at 20+.
  for (const cube of [...cubes].sort(byWorst)) {
    if (nodes > budgetEnd - 2000000) break;
    if (cube.len === Infinity || cube.len < 20) continue;
    for (const view of cube.views) {
      const col = collectStates(view, 12, Math.min(12000000, budgetEnd - nodes));
      tryCollected(cube, view, col.states, cube.len - 1, Math.min(20000000, budgetEnd - nodes));
      if (cube.len < 20 || nodes > budgetEnd - 2000000) break;
    }
  }
  // Phase D: d1=13 collections, views ranked by their best lb so far,
  // worst cubes first; one view at a time, try after each collection.
  const phaseD = (minLen) => {
    for (const cube of [...cubes].sort(byWorst)) {
      if (nodes > budgetEnd - 5000000) return;
      if (cube.len === Infinity || cube.len < minLen) continue;
      const ranked = [...cube.views].sort((a, b) => {
        const la = a.cache && a.cache.states.length ? a.cache.states[0].lb : 999;
        const lb2 = b.cache && b.cache.states.length ? b.cache.states[0].lb : 999;
        return la - lb2;
      });
      for (const view of ranked) {
        if (nodes > budgetEnd - 5000000) return;
        if (view.cache && view.cache.d1max >= 13) continue;
        const col = collectStates(view, 13, Math.min(130000000, budgetEnd - nodes));
        tryCollected(cube, view, col.states, cube.len - 1, Math.min(25000000, budgetEnd - nodes));
        if (cube.len < minLen) break;
      }
    }
  };
  phaseD(20);
  phaseD(19);
  // Phase E: mop-up with the original ladder + premove rounds while
  // budget remains.
  let guard = 0;
  while (nodes < budgetEnd - 500000 && guard++ < 100000) {
    let target = null;
    for (const c of cubes) {
      if (c.proven || c.len === Infinity || c.len <= STOP_LEN) continue;
      if ((c.fails || 0) >= 3) continue;
      if (target === null || c.len > target.len) target = c;
    }
    if (target === null) break;
    const before = target.len;
    attemptImprove(target);
    if (target.len === before) target.fails = (target.fails || 0) + 1;
    else target.fails = 0;
  }
}

// ---------- driver ----------
// v3: 4-corner x 4-edge phase-2 bound (U and D layers) + phased budget
// pipeline (screen d1<=11, complete d1<=12, ranked d1=13, premove mop-up).
function main() {
  buildMoveTables();
  buildPruningTables();
  const inputDir = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const outputDir = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(inputDir).sort();
  const cubes = [];
  for (const id of ids) {
    let text;
    try {
      text = readFileSync(join(inputDir, id, 'cube.txt'), 'utf8');
    } catch {
      continue;
    }
    const cubie = cubieFromFacelets(text.trim());
    if (cubie === null) continue;
    cubes.push({ id, cubie, moves: null, len: Infinity, proven: false, fails: 0, premoveTriedAt: -1, views: null });
  }
  runSolver(cubes, TOTAL_NODES);
  for (const c of cubes) {
    const text = (c.moves === null ? [] : c.moves).map((m) => MOVE_LABEL[m]).join(' ') + '\n';
    mkdirSync(join(outputDir, c.id), { recursive: true });
    writeFileSync(join(outputDir, c.id, 'solution.txt'), text);
  }
  console.error('solver2: nodes=' + nodes + ' lens=' + cubes.map((c) => (c.len === Infinity ? -1 : c.len)).join(',') + ' proven=' + cubes.map((c) => (c.proven ? 1 : 0)).join(''));
}

if ((process.argv[1] ?? '').endsWith('main.ts')) main();

export { cubieFromFacelets, cubieToFacelets, composeState, invertCubie, applyMove, sequenceSolves, mergeCleanup, invertSequence, invertMove, rotatedCubie, unrotateMoves, buildMoveTables, buildPruningTables, phase1Bound, phase2Bound, runSolver, MOVES, MOVE_LABEL };
export { twistCoord, twistToCo, flipCoord, flipToEo, sliceCoord, sliceFlagsOf, permRank, permUnrank };

export { placementRank, placementUnrank, c4e4Of, phase2Bound44, prun44U, prun44D, c4TabU, e4TabU, c4TabD, e4TabD };
export function g1RandomState(rand) {
  let s = solvedCubie();
  let last = -1;
  for (let i = 0; i < 40; i++) {
    let mi = (rand() * 10) | 0;
    if (mi === last) mi = (mi + 1) % 10;
    last = mi;
    s = composeState(s, MOVES[G1_MOVES[mi]]);
  }
  return s;
}
export { solvedCubie, G1_MOVES };
