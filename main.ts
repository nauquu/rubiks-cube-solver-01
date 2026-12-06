// Rubik's Cube solver: Kociemba two-phase, written from scratch for Make.Fun
// rubiks-cube-solver-01-run-20261206.
//
// Method: phase 1 brings the cube into the subgroup G1 (oriented corners and
// edges, E-slice edges in their slice) with IDA* over (twist, flip, slice)
// coordinates and pruning tables built by BFS at startup; phase 2 solves inside
// G1 over (corner perm, UD-edge perm, slice perm) with its own pruning tables.
// The search deepens over the total move count (anytime: keep the best solution
// found) with a fixed NODE budget shared across the 10 cubes, never the wall
// clock, so two runs write byte-identical output.
//
// The facelet string and the six face turns follow the kit's checker contract
// (program/scorer/checker/cube.mjs): 54 facelets in Kociemba order U,R,F,D,L,B,
// moves U,R,F,D,L,B with optional 2 or ', half-turn metric.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const FACES = 'URFDLB';
const MOVE_NAMES = ['U', 'U2', "U'", 'R', 'R2', "R'", 'F', 'F2', "F'", 'D', 'D2', "D'", 'L', 'L2', "L'", 'B', 'B2', "B'"];

// The six face turns as cubie permutations (the kit's BASIC tables, the shared
// contract of checker and generator). cp/co: 8 corners; ep/eo: 12 edges.
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] },
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] },
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] },
];

// Facelet indices of each corner / edge position, from the net in the kit's
// cube.mjs header. Corners: URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB.
// Edges: UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR.
const CORNER_FACELET = [[8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11], [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51]];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_FACELET = [[5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25], [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14]];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320, 362880, 3628800, 39916800, 479001600];
const POW3 = [1, 3, 9, 27, 81, 243, 729];
const POW2 = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];

function cnk(n, k) {
  if (k < 0 || k > n || n < 0) return 0;
  return FACT[n] / (FACT[k] * FACT[n - k]);
}

// ---------- cubie helpers ----------
function identityMove() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}

// The move "apply A, then B" as one move (same multiply convention as the kit).
function composeMove(A, B) {
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  for (let i = 0; i < 8; i++) { cp[i] = A.cp[B.cp[i]]; co[i] = (A.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { ep[i] = A.ep[B.ep[i]]; eo[i] = (A.eo[B.ep[i]] + B.eo[i]) % 2; }
  return { cp, co, ep, eo };
}

// The 18 moves, index face*3+power (power 0 quarter, 1 half, 2 prime).
const MOVES = [];
for (let f = 0; f < 6; f++) {
  let cur = identityMove();
  for (let p = 0; p < 3; p++) { cur = composeMove(cur, BASIC[f]); MOVES.push(cur); }
}

// The 10 moves that stay inside G1: U,U2,U',D,D2,D',R2,L2,F2,B2.
const G1MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16];
const G1FACES = [0, 0, 0, 3, 3, 3, 1, 4, 2, 5];

function fromFacelets(s) {
  if (typeof s !== 'string' || s.length !== 54) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const cp = new Array(8);
  const co = new Array(8);
  const ep = new Array(12);
  const eo = new Array(12);
  const seenC = new Array(8).fill(false);
  const seenE = new Array(12).fill(false);
  for (let i = 0; i < 8; i++) {
    const fl = CORNER_FACELET[i];
    let ori = 0;
    while (ori < 3 && s[fl[ori]] !== 'U' && s[fl[ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const c0 = s[fl[ori]];
    const c1 = s[fl[(ori + 1) % 3]];
    const c2 = s[fl[(ori + 2) % 3]];
    let j = -1;
    for (let k = 0; k < 8; k++) {
      const cc = CORNER_COLOR[k];
      if (cc[0] === c0 && cc[1] === c1 && cc[2] === c2) { j = k; break; }
    }
    if (j < 0 || seenC[j]) return null;
    seenC[j] = true;
    cp[i] = j;
    co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const fl = EDGE_FACELET[i];
    const a = s[fl[0]];
    const b = s[fl[1]];
    let j = -1;
    let o = 0;
    for (let k = 0; k < 12; k++) {
      const ec = EDGE_COLOR[k];
      if (ec[0] === a && ec[1] === b) { j = k; o = 0; break; }
      if (ec[0] === b && ec[1] === a) { j = k; o = 1; break; }
    }
    if (j < 0 || seenE[j]) return null;
    seenE[j] = true;
    ep[i] = j;
    eo[i] = o;
  }
  return { cp, co, ep, eo };
}

function toFacelets(c) {
  const out = new Array(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_COLOR[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_COLOR[c.ep[i]][n];
  return out.join('');
}

// ---------- coordinates ----------
// twist: corner orientation, 0..2186 (co[7] is determined by co[0..6]).
function twistOf(co) {
  let t = 0;
  for (let i = 0; i < 7; i++) t += co[i] * POW3[6 - i];
  return t;
}
function coOf(t) {
  const co = new Array(8).fill(0);
  let s = 0;
  for (let i = 6; i >= 0; i--) { co[i] = t % 3; s += co[i]; t = (t / 3) | 0; }
  co[7] = (3 - (s % 3)) % 3;
  return co;
}
// flip: edge orientation, 0..2047 (eo[11] is determined by eo[0..10]).
function flipOf(eo) {
  let f = 0;
  for (let i = 0; i < 11; i++) f += eo[i] * POW2[10 - i];
  return f;
}
function eoOf(f) {
  const eo = new Array(12).fill(0);
  let s = 0;
  for (let i = 10; i >= 0; i--) { eo[i] = f % 2; s += eo[i]; f = (f / 2) | 0; }
  eo[11] = s % 2;
  return eo;
}
// slice: which 4 of the 12 edge slots hold E-slice edges, 0..494.
// Ranked so the solved state (slice edges in slots 8..11) is 0.
function sliceRankFromPositions(pos) {
  return 494 - (cnk(pos[0], 1) + cnk(pos[1], 2) + cnk(pos[2], 3) + cnk(pos[3], 4));
}
function sliceOf(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  return sliceRankFromPositions(pos);
}
function sliceOfBool(is) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (is[i]) pos.push(i);
  return sliceRankFromPositions(pos);
}
function isSliceOf(s) {
  const is = new Array(12).fill(false);
  let rem = 494 - s;
  let p4 = 11;
  while (cnk(p4, 4) > rem) p4--;
  rem -= cnk(p4, 4);
  is[p4] = true;
  let p3 = p4 - 1;
  while (cnk(p3, 3) > rem) p3--;
  rem -= cnk(p3, 3);
  is[p3] = true;
  let p2 = p3 - 1;
  while (cnk(p2, 2) > rem) p2--;
  rem -= cnk(p2, 2);
  is[p2] = true;
  let p1 = p2 - 1;
  while (cnk(p1, 1) > rem) p1--;
  is[p1] = true;
  return is;
}
// Permutation coordinate (Lehmer code), 0..n!-1; solved permutation is 0.
function permCoord(p) {
  let c = 0;
  for (let i = 0; i < p.length - 1; i++) {
    let s = 0;
    for (let j = i + 1; j < p.length; j++) if (p[j] < p[i]) s++;
    c += s * FACT[p.length - 1 - i];
  }
  return c;
}
function permOf(c, n) {
  const p = new Array(n);
  const used = new Array(n).fill(false);
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    const q = (c / f) | 0;
    c %= f;
    let cnt = -1;
    for (let j = 0; j < n; j++) {
      if (!used[j]) {
        cnt++;
        if (cnt === q) { p[i] = j; used[j] = true; break; }
      }
    }
  }
  return p;
}

// ---------- move tables (built at startup) ----------
let twistMove;
let flipMove;
let sliceMove;
let cpMove2;
let epMove2;
let spMove2;
let twistFlipPrun;
let sliceTwistPrun;
let sliceFlipPrun;
let cpSlicePrun;
let epSlicePrun;

function buildMoveTables() {
  twistMove = new Uint16Array(2187 * 18);
  for (let t = 0; t < 2187; t++) {
    const co = coOf(t);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const co2 = new Array(8);
      for (let i = 0; i < 8; i++) co2[i] = (co[M.cp[i]] + M.co[i]) % 3;
      twistMove[t * 18 + m] = twistOf(co2);
    }
  }
  flipMove = new Uint16Array(2048 * 18);
  for (let f = 0; f < 2048; f++) {
    const eo = eoOf(f);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const eo2 = new Array(12);
      for (let i = 0; i < 12; i++) eo2[i] = (eo[M.ep[i]] + M.eo[i]) % 2;
      flipMove[f * 18 + m] = flipOf(eo2);
    }
  }
  sliceMove = new Uint16Array(495 * 18);
  for (let s = 0; s < 495; s++) {
    const is = isSliceOf(s);
    for (let m = 0; m < 18; m++) {
      const M = MOVES[m];
      const is2 = new Array(12);
      for (let i = 0; i < 12; i++) is2[i] = is[M.ep[i]];
      sliceMove[s * 18 + m] = sliceOfBool(is2);
    }
  }
  cpMove2 = new Uint16Array(40320 * 10);
  for (let c = 0; c < 40320; c++) {
    const cp = permOf(c, 8);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1MOVES[mi]];
      const cp2 = new Array(8);
      for (let i = 0; i < 8; i++) cp2[i] = cp[M.cp[i]];
      cpMove2[c * 10 + mi] = permCoord(cp2);
    }
  }
  epMove2 = new Uint16Array(40320 * 10);
  for (let e = 0; e < 40320; e++) {
    const ep = permOf(e, 8);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1MOVES[mi]];
      const ep2 = new Array(8);
      for (let i = 0; i < 8; i++) ep2[i] = ep[M.ep[i]];
      epMove2[e * 10 + mi] = permCoord(ep2);
    }
  }
  spMove2 = new Uint8Array(24 * 10);
  for (let s = 0; s < 24; s++) {
    const sp = permOf(s, 4);
    for (let mi = 0; mi < 10; mi++) {
      const M = MOVES[G1MOVES[mi]];
      const sp2 = new Array(4);
      for (let i = 0; i < 4; i++) sp2[i] = sp[M.ep[i + 8] - 8];
      spMove2[s * 10 + mi] = permCoord(sp2);
    }
  }
}

// BFS pruning table over a pair of coordinates: index a*sizeB+b, transitions
// from the two move tables. Depth 255 means unreached (must not happen).
function bfs2(sizeA, sizeB, tabA, tabB, nMoves) {
  const size = sizeA * sizeB;
  const prun = new Uint8Array(size).fill(255);
  const q = new Int32Array(size);
  prun[0] = 0;
  q[0] = 0;
  let head = 0;
  let tail = 1;
  while (head < tail) {
    const idx = q[head++];
    const d = prun[idx];
    const a = (idx / sizeB) | 0;
    const b = idx % sizeB;
    const ba = a * nMoves;
    const bb = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nidx = tabA[ba + m] * sizeB + tabB[bb + m];
      if (prun[nidx] === 255) { prun[nidx] = d + 1; q[tail++] = nidx; }
    }
  }
  return prun;
}

function buildPruningTables() {
  twistFlipPrun = bfs2(2187, 2048, twistMove, flipMove, 18);
  sliceTwistPrun = bfs2(495, 2187, sliceMove, twistMove, 18);
  sliceFlipPrun = bfs2(495, 2048, sliceMove, flipMove, 18);
  cpSlicePrun = bfs2(40320, 24, cpMove2, spMove2, 10);
  epSlicePrun = bfs2(40320, 24, epMove2, spMove2, 10);
}

// ---------- whole-cube rotations (3 orthogonal axes) ----------
// Each facelet position has 3D coordinates on the cube surface, from the net
// in the kit's cube.mjs header: U row 0 is by B, row 2 by F; F row 0 is by U;
// D row 0 is by F; R col 0 is by F, col 2 by B; L col 0 is by B, col 2 by F;
// B col 0 is by R, col 2 by L.
function faceletXYZ() {
  const pos = new Array(54);
  const nor = new Array(54);
  for (let f = 0; f < 6; f++) {
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const idx = f * 9 + r * 3 + c;
        let x;
        let y;
        let z;
        let nx;
        let ny;
        let nz;
        if (f === 0) { x = c - 1; y = 1; z = r - 1; nx = 0; ny = 1; nz = 0; }
        else if (f === 1) { x = 1; y = 1 - r; z = 1 - c; nx = 1; ny = 0; nz = 0; }
        else if (f === 2) { x = c - 1; y = 1 - r; z = 1; nx = 0; ny = 0; nz = 1; }
        else if (f === 3) { x = c - 1; y = -1; z = 1 - r; nx = 0; ny = -1; nz = 0; }
        else if (f === 4) { x = -1; y = 1 - r; z = c - 1; nx = -1; ny = 0; nz = 0; }
        else { x = 1 - c; y = 1 - r; z = -1; nx = 0; ny = 0; nz = -1; }
        pos[idx] = [x, y, z];
        nor[idx] = [nx, ny, nz];
      }
    }
  }
  return { pos, nor };
}

// A rotation is a 3x3 matrix on (x,y,z). Returns {perm, invPerm, invFace}:
// perm[p] = the position the sticker at p moves to under the rotation;
// invPerm[p] = the old position of the sticker now at p; invFace[g] = the
// original face a move on face g in the rotated frame corresponds to.
function makeAxis(mx) {
  const { pos, nor } = faceletXYZ();
  const keyOf = (p, n) => p[0] + ',' + p[1] + ',' + p[2] + '|' + n[0] + ',' + n[1] + ',' + n[2];
  const byKey = new Map();
  for (let i = 0; i < 54; i++) byKey.set(keyOf(pos[i], nor[i]), i);
  const rot = (v) => [
    mx[0][0] * v[0] + mx[0][1] * v[1] + mx[0][2] * v[2],
    mx[1][0] * v[0] + mx[1][1] * v[1] + mx[1][2] * v[2],
    mx[2][0] * v[0] + mx[2][1] * v[1] + mx[2][2] * v[2],
  ];
  const perm = new Array(54);
  for (let p = 0; p < 54; p++) perm[p] = byKey.get(keyOf(rot(pos[p]), rot(nor[p])));
  const invPerm = new Array(54);
  for (let p = 0; p < 54; p++) invPerm[perm[p]] = p;
  // Face map: R(f) = face of the rotated centre of f.
  const faceMap = new Array(6);
  for (let f = 0; f < 6; f++) faceMap[f] = (perm[f * 9 + 4] / 9) | 0;
  const invFace = new Array(6);
  for (let f = 0; f < 6; f++) invFace[faceMap[f]] = f;
  return { perm, invPerm, faceMap, invFace };
}

const IDENTITY3 = [[1, 0, 0], [0, 1, 0], [0, 0, 1]];
// (x,y,z) -> (x,z,-y): F becomes the new U.
const ROT_X_MINUS = [[1, 0, 0], [0, 0, 1], [0, -1, 0]];
// (x,y,z) -> (-y,x,z): R becomes the new U.
const ROT_Z_PLUS = [[0, -1, 0], [1, 0, 0], [0, 0, 1]];
const AXES = [makeAxis(IDENTITY3), makeAxis(ROT_X_MINUS), makeAxis(ROT_Z_PLUS)];

// Re-express a facelet string in a rotated frame: the sticker now at position
// p came from old position invPerm[p], and its colour is renamed by the face
// map (the colour's centre moved to faceMap of its old face). The solved cube
// stays solved, and centres keep reading their own face.
function rotateFacelets(s, ax) {
  const A = AXES[ax];
  const out = new Array(54);
  for (let p = 0; p < 54; p++) {
    const c = s[A.invPerm[p]];
    out[p] = FACES[A.faceMap[FACES.indexOf(c)]];
  }
  return out.join('');
}

function rotatedCubie(cubie, ax) {
  return fromFacelets(rotateFacelets(toFacelets(cubie), ax));
}

// ---------- search state ----------
let nodes = 0;
let p1nodes = 0;
let p2nodes = 0;
let g1tried = 0;
let nodeLimit = 0;
let aborted = false;
let bestLen = Infinity;
let bestPath = null;
let bestAxis = 0;
let curAxis = 0;
let curCube = null;
let initCp = null;
let initEp = null;
let curP1Depth = 0;
const p1path = new Array(32);
const p2path = new Array(32);
const rpCp = new Array(8);
const rpEp = new Array(12);
const rpCp2 = new Array(8);
const rpEp2 = new Array(12);
const rpEp8 = new Array(8);
const rpSp4 = new Array(4);

function checkBudget() {
  if ((nodes & 1023) === 0 && nodes >= nodeLimit) { aborted = true; return true; }
  return false;
}

// Phase-2 coordinates of the G1 state reached by p1path[0..curP1Depth),
// replayed from the cube's initial cubie state. Null when not in G1.
function phase2Coords() {
  for (let i = 0; i < 8; i++) rpCp[i] = initCp[i];
  for (let i = 0; i < 12; i++) rpEp[i] = initEp[i];
  for (let d = 0; d < curP1Depth; d++) {
    const M = MOVES[p1path[d]];
    for (let i = 0; i < 8; i++) rpCp2[i] = rpCp[M.cp[i]];
    for (let i = 0; i < 12; i++) rpEp2[i] = rpEp[M.ep[i]];
    for (let i = 0; i < 8; i++) rpCp[i] = rpCp2[i];
    for (let i = 0; i < 12; i++) rpEp[i] = rpEp2[i];
  }
  for (let i = 0; i < 8; i++) if (rpEp[i] >= 8) return null;
  for (let i = 8; i < 12; i++) if (rpEp[i] < 8) return null;
  const cp = permCoord(rpCp);
  for (let i = 0; i < 8; i++) rpEp8[i] = rpEp[i];
  const ep = permCoord(rpEp8);
  for (let i = 0; i < 4; i++) rpSp4[i] = rpEp[i + 8] - 8;
  const sp = permCoord(rpSp4);
  return [cp, ep, sp];
}

// Phase-2 DFS inside G1. Returns true when a solution was recorded or the
// search aborted; false when the tree at this limit was exhausted.
function dfs2(cp, ep, sp, depth, limit, lastFace) {
  nodes++;
  p2nodes++;
  if (checkBudget()) return true;
  if (cp === 0 && ep === 0 && sp === 0) {
    bestLen = curP1Depth + depth;
    const raw = p1path.slice(0, curP1Depth);
    for (let i = 0; i < depth; i++) raw.push(p2path[i]);
    bestPath = raw;
    bestAxis = curAxis;
    const inv = AXES[curAxis].invFace;
    const orig = new Array(raw.length);
    for (let i = 0; i < raw.length; i++) orig[i] = inv[(raw[i] / 3) | 0] * 3 + (raw[i] % 3);
    curCube.moves = orig;
    curCube.len = orig.length;
    return true;
  }
  if (depth === limit) return false;
  const rem = limit - depth;
  let h = cpSlicePrun[cp * 24 + sp];
  const h2 = epSlicePrun[ep * 24 + sp];
  if (h2 > h) h = h2;
  if (h > rem) return false;
  for (let mi = 0; mi < 10; mi++) {
    const f = G1FACES[mi];
    if (f === lastFace) continue;
    if (lastFace >= 0 && lastFace < 3 && f === lastFace + 3) continue;
    p2path[depth] = G1MOVES[mi];
    if (dfs2(cpMove2[cp * 10 + mi], epMove2[ep * 10 + mi], spMove2[sp * 10 + mi], depth + 1, limit, f)) return true;
    if (aborted) return true;
  }
  return false;
}

// ---------- collect G1 states, then try phase 2 in order of promise ----------
// The phase-1 tree is enumerated ONCE per (cube, axis) up to d1max, collecting
// every G1 state (deduped by its phase-2 coords, keeping the shortest phase-1
// path). Afterwards the states are tried in order of increasing lower bound
// d1 + h2, so the first phase-2 attempts are the ones that can give the
// shortest totals; once bestLen is set, only states that can still beat it
// are attempted. This avoids re-enumerating the phase-1 tree for every total
// limit and avoids phase-2 searches on hopeless G1 states.
let g1map = new Map();

function collectDFS(tw, fl, sl, depth, limit, lastFace) {
  nodes++;
  p1nodes++;
  if (checkBudget()) return true;
  if (tw === 0 && fl === 0 && sl === 0) {
    curP1Depth = depth;
    const coords = phase2Coords();
    if (coords !== null) {
      const key = (coords[0] * 40320 + coords[1]) * 24 + coords[2];
      const prev = g1map.get(key);
      if (prev === undefined || depth < prev.d1) {
        g1map.set(key, { d1: depth, cp: coords[0], ep: coords[1], sp: coords[2], path: p1path.slice(0, depth) });
      }
    }
  }
  if (depth === limit) return false;
  const rem = limit - depth;
  let h = twistFlipPrun[tw * 2048 + fl];
  const ha = sliceTwistPrun[sl * 2187 + tw];
  if (ha > h) h = ha;
  const hb = sliceFlipPrun[sl * 2048 + fl];
  if (hb > h) h = hb;
  if (h > rem) return false;
  for (let m = 0; m < 18; m++) {
    const f = (m / 3) | 0;
    if (f === lastFace) continue;
    if (lastFace >= 0 && lastFace < 3 && f === lastFace + 3) continue;
    p1path[depth] = m;
    if (collectDFS(twistMove[tw * 18 + m], flipMove[fl * 18 + m], sliceMove[sl * 18 + m], depth + 1, limit, f)) return true;
    if (aborted) return true;
  }
  return false;
}

// Try phase 2 on the collected G1 states, best lower bound first. A state is
// only attempted while its lower bound is below the best solution so far, so
// the loop stops as soon as no collected state can improve it.
function tryStates() {
  const arr = [...g1map.values()];
  for (const st of arr) st.lb = st.d1 + Math.max(cpSlicePrun[st.cp * 24 + st.sp], epSlicePrun[st.ep * 24 + st.sp]);
  arr.sort((a, b) => a.lb - b.lb);
  for (const st of arr) {
    if (st.lb >= bestLen) break;
    if (aborted) break;
    const limit = Math.min(bestLen - 1 - st.d1, 18);
    const h2 = st.lb - st.d1;
    if (h2 > limit) continue;
    g1tried++;
    curP1Depth = st.d1;
    for (let i = 0; i < st.d1; i++) p1path[i] = st.path[i];
    for (let lim = h2; lim <= limit; lim++) {
      const found = dfs2(st.cp, st.ep, st.sp, 0, lim, -1);
      if (aborted) break;
      if (found) break;
    }
    if (aborted) break;
  }
}

// Solve one cube on one axis: collect G1 states up to d1max (70% of the axis
// budget), then try phase 2 on them with the rest. Returns 'ok' when a
// solution was recorded, 'aborted' when the node budget ran out, 'empty'
// when the enumeration finished without any solution.
function solveAxis(cube, ax, d1max, budget) {
  curCube = cube;
  curAxis = ax;
  const rc = ax === 0 ? cube.cubie : rotatedCubie(cube.cubie, ax);
  if (rc === null) return 'empty';
  initCp = rc.cp;
  initEp = rc.ep;
  const startNodes = nodes;
  nodeLimit = nodes + Math.floor(budget * 0.7);
  aborted = false;
  g1map = new Map();
  const lb = lowerBound(rc);
  collectDFS(lb.tw, lb.fl, lb.sl, 0, d1max, -1);
  const collectUsed = nodes - startNodes;
  nodeLimit = nodes + Math.max(0, budget - collectUsed);
  aborted = false;
  tryStates();
  if (aborted) return 'aborted';
  return bestPath !== null ? 'ok' : 'empty';
}

function lowerBound(cubie) {
  const tw = twistOf(cubie.co);
  const fl = flipOf(cubie.eo);
  const sl = sliceOf(cubie.ep);
  let h = twistFlipPrun[tw * 2048 + fl];
  const ha = sliceTwistPrun[sl * 2187 + tw];
  if (ha > h) h = ha;
  const hb = sliceFlipPrun[sl * 2048 + fl];
  if (hb > h) h = hb;
  return { tw, fl, sl, h };
}

// First solution for a cube on axis 0 (phase-1 depth up to 11).
function solveFirst(cube, budget) {
  curCube = cube;
  bestLen = Infinity;
  bestPath = null;
  bestAxis = 0;
  const r = solveAxis(cube, 0, 11, budget);
  return r === 'ok';
}

// Safety net: deeper enumeration (phase-1 depth up to 12) on axis 0.
function fallbackSolve(cube, budget) {
  curCube = cube;
  bestLen = cube.len === Infinity ? Infinity : cube.len;
  const r = solveAxis(cube, 0, 12, budget);
  return r === 'ok';
}

// Improve one cube with the leftover bank: untried (axis, d1max) combos, in
// order. A combo fully completed without aborting is marked tried; an aborted
// combo stays untried for a later pass. The cube is proven (nothing left to
// try) once every combo is tried.
const IMPROVE_COMBOS = [[1, 11], [2, 11], [0, 12], [1, 12], [2, 12]];
function improveCube(cube, budget) {
  curCube = cube;
  bestLen = cube.len;
  const per = Math.floor(budget / IMPROVE_COMBOS.length);
  for (const [ax, d1max] of IMPROVE_COMBOS) {
    if (cube.len <= 14) return;
    const key = ax + ':' + d1max;
    if (cube.tried.has(key)) continue;
    const r = solveAxis(cube, ax, d1max, per);
    if (r !== 'aborted') cube.tried.add(key);
    if (aborted) return;
  }
  if (cube.tried.size >= IMPROVE_COMBOS.length) cube.proven = true;
}

// ---------- driver ----------
// Fixed node budget for the whole run (calibrated locally; the grading machine
// may be slower, so the wall target stays well under the 60 s cap). The bank
// is shared: a cube that finishes early leaves its share for the harder ones.
const TOTAL_NODES = 60000000;
const PER_ATTEMPT = 4000000;
const FALLBACK_NODES = 2000000;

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
    const cubie = fromFacelets(text.trim());
    if (cubie === null) continue;
    cubes.push({ id, cubie, moves: null, len: Infinity, proven: false, tried: new Set() });
  }
  // Pass 1: a first solution for every cube, each taking an equal share of the
  // remaining bank; unused share carries over to the next cubes.
  for (let i = 0; i < cubes.length; i++) {
    const remaining = cubes.length - i;
    const alloc = Math.floor((TOTAL_NODES - nodes) / remaining);
    if (alloc <= 0) break;
    if (!solveFirst(cubes[i], alloc)) {
      const extra = Math.min(FALLBACK_NODES, Math.floor((TOTAL_NODES - nodes) / remaining));
      if (extra > 0) fallbackSolve(cubes[i], extra);
    }
  }
  // Pass 2: spend the leftover bank shortening solutions (longest first),
  // other axes first, then deeper on axis 0. Stop at 14 moves per cube.
  while (TOTAL_NODES - nodes > 500000) {
    let target = null;
    for (const c of cubes) {
      if (!c.proven && c.len !== Infinity && c.len > 14 && (target === null || c.len > target.len)) target = c;
    }
    if (target === null) break;
    const before = nodes;
    improveCube(target, Math.min(TOTAL_NODES - nodes, PER_ATTEMPT));
    if (nodes - before === 0) break;
  }
  for (const c of cubes) {
    const text = (c.moves === null ? [] : c.moves).map((m) => MOVE_NAMES[m]).join(' ') + '\n';
    mkdirSync(join(outputDir, c.id), { recursive: true });
    writeFileSync(join(outputDir, c.id, 'solution.txt'), text);
  }
  console.error('solver: nodes=' + nodes + ' p1=' + p1nodes + ' p2=' + p2nodes + ' g1tried=' + g1tried + ' lens=' + cubes.map((c) => (c.len === Infinity ? -1 : c.len)).join(',') + ' proven=' + cubes.map((c) => (c.proven ? 1 : 0)).join(''));
}

// Run only when executed directly (node main.ts); importing the module for
// tests must not run the solver.
if ((process.argv[1] ?? '').endsWith('main.ts')) main();

export { fromFacelets, toFacelets, twistOf, coOf, flipOf, eoOf, sliceOf, sliceOfBool, isSliceOf, permCoord, permOf, MOVES, BASIC, AXES, rotateFacelets, rotatedCubie, buildMoveTables, buildPruningTables, lowerBound, MOVE_NAMES };
export { twistMove, flipMove, sliceMove, cpMove2, epMove2, spMove2, twistFlipPrun, sliceTwistPrun, sliceFlipPrun, cpSlicePrun, epSlicePrun };
