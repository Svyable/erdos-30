# Verification log — Erdős 30 (2026-12-08, Attacker 30)

## erdosproblems.com/30 (fetched live)

- Status: OPEN. Asks: for every ε > 0, `h(N) = N^{1/2} + O_ε(N^ε)`?
- Records: Erdős–Turán [ErTu41] `h(N) ≤ N^{1/2} + O(N^{1/4})`; Lindström
  [Li69] sharp form `h(N) ≤ N^{1/2} + N^{1/4} + 1`; BFR21 `0.998 N^{1/4}`;
  O'Bryant [OB22]; current record Carter–Hunter–O'Bryant [CHO25]
  `h(N) ≤ N^{1/2} + 0.98183 N^{1/4} + O(1)`; Singer [Si38]
  `h(N) ≥ (1 − o(1)) N^{1/2}`.

## fc `FormalConjectures/ErdosProblems/30.lean`

- Local clone `~/workspace/erdos-cook/fc-1168-port`, HEAD `356751ee`.
- Upstream `main` re-fetched live 2026-12-08
  (`raw.githubusercontent.com/google-deepmind/formal-conjectures/main/.../30.lean`,
  blob sha `97cfc549f40add9dc2da816bdc46ec07ef4343ce`):
  - `erdos_turan` (line 79): still `sorry` (line 81), NO `formal_proof` link.
  - `lindstrom` (line 89): still `sorry` (line 91); `formal_proof` link
    `PALOMAR-2026-11-29-000061` at line 88.
  - `singer` (line 124): still `sorry` (line 126).
  - `balogh_furedi_roy`, `obryant`, `carter_hunter_obryant`: still sorry.
  - Textbook lemmas `elementary_difference_count`, `distinct_sums_card`,
    `erdos_turan_counting`, `lindstrom_weak`: proved in fc.
- `h` is `Finset.maxSidonSubsetCard (Finset.Icc 1 N)`; `IsSidon` /
  `maxSidonSubsetCard` / `le_maxSidonSubsetCard_iff` live in
  `FormalConjecturesForMathlib/Combinatorics/Basic.lean` (NOT in Mathlib —
  confirmed by grep: no `Sidon` in Mathlib v4.35.0-rc2).

## Palomar `PALOMAR-2026-11-29-000061` (fetched live via data.palomar-registry.org)

- Registered, v1, title "Erdos Combinatorial Number Theory Formalizations
  (#1, #30, #329, #350, #470)". Source `aimer-qz/erdos-406-lean4-certified`
  @ `b3f9d6461e07c49ba54d0f34daf7b46116135dfc`, toolchain v4.36.0.
- Theorem list includes `PalomarErdos.erdos_30_lindstrom`; NO `erdos_turan`
  asymptotic variant exists in the entry.
- `Erdos30.lean` (371 lines, fetched from the source repo at that commit):
  sorry-free Lindström proof; the Lean source this package adapts, with
  attribution. Proof idea: step-`r` differences (`1 ≤ r ≤ k`,
  `k = ⌊N^{1/4}⌋ + 1`) are distinct by Sidon, telescoping bounds their sum,
  giving `T² ≤ k(k+1)N`.

## Build status (2026-12-08 ~04:30 CST)

- Scaffold complete: `Challenge.lean`, `Erdos30.lean`, `Solution.lean`,
  `formalization.yaml` (draft), `lakefile.toml`, `lean-toolchain`
  (v4.35.0-rc2), `README.md`.
- `lake build Challenge` attempted: lake wanted to rebuild ~2000 Mathlib
  targets through the symlinked packages — abandoned in favour of direct
  `lean` with explicit `LEAN_PATH` at the prebuilt v4.35.0-rc2 oleans
  (pattern used by the 460 burner).
- Direct `lean Challenge.lean` (PID 22652, log `/tmp/lean30-challenge.log`)
  still running after 14+ min with no output: cell load average ~13 on
  1.5 shared CPUs, many sibling attacker builds running concurrently.
  Lean is alive (RSS ~390MB, slowly progressing through olean loading)
  but a local build is infeasible in reasonable time on this cell.
- **Nothing is Lean-checked.** `Erdos30.lean` / `Solution.lean` are written,
  not elaborated. One known fix already applied from the first build
  attempt: `Mathlib.Data.Finset.Lattice` does not exist;
  `Finset.le_sup_iff` is in `Mathlib.Data.Finset.Lattice.Fold`.
- Resume: when the cell is quiet, run
  `export B=~/workspace/erdos-cook/erdos-514/.lake/packages` with LEAN_PATH
  over the nine package build dirs (see README), then
  `lean Challenge.lean && lean Erdos30.lean && lean Solution.lean`
  from the `30/` dir (Erdos30/Solution need the 30/ dir on the path too —
  use `lake build` or add `.lake/build/lib/lean` once built).
  Or wait for CI on a future PR to be the checker.
