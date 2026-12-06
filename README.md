# Rubik's Cube solver (two-phase)

A from-scratch Kociemba two-phase solver in TypeScript, written for the
Make.Fun competition `rubiks-cube-solver-01-run-20261206`.

## How it works

- Phase 1 brings the cube into the subgroup G1 (oriented corners and edges,
  E-slice edges in their slice) over the coordinates twist (2187), flip
  (2048) and slice (495), with pruning tables built by BFS at startup.
- Phase 2 solves inside G1 over corner perm (40320), UD-edge perm (40320)
  and slice perm (24), with its own pruning tables.
- Instead of re-enumerating the phase-1 tree for every total limit, the
  solver enumerates all G1 states once per (cube, axis) up to phase-1 depth
  11 (12 on improvement passes), sorts them by the lower bound
  d1 + h2, and runs phase-2 IDA* on them in that order, keeping the best
  total found. Three orthogonal axes (U, F, R as up) are tried.
- The search is budgeted by a fixed NODE count shared across the 10 cubes
  (never the wall clock), so two runs write byte-identical output.

## Run

```
MAKEFUN_INPUT_DIR=<input> MAKEFUN_OUTPUT_DIR=<output> node main.ts
```

Reads `<input>/<id>/cube.txt` (54-letter Kociemba facelet string) and writes
`<output>/<id>/solution.txt` (moves separated by spaces, half-turn metric).

## Practice score

Grade-local on the kit practice set: **647,940** (house baseline two-phase
1.0.0: 585,405), both executions ~3.7 s of the 60 s wall budget,
byte-identical outputs.
