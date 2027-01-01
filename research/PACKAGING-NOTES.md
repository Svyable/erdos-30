# Packaging and provenance notes

These are the working notes that used to be the repository README (December 8, 2026). They predate the Singer, asymptotic and Carter–Hunter–O'Bryant proofs, so their status lines are historical. See the [README](../README.md) for the current state.

## Problem (one line)

`h(N)` = max size of a Sidon set in `{1, …, N}`. Erdős–Turán proved
`h(N) ≤ N^{1/2} + O(N^{1/4})`; Singer proved `h(N) ≥ (1−o(1)) N^{1/2}`.

## Verification (done firsthand, 2026-12-08)

- **erdosproblems.com/30** (read live): problem is OPEN — asks whether
  `h(N) = N^{1/2} + O_ε(N^ε)` for every `ε > 0`. It records the ET bound
  `N^{1/2} + O(N^{1/4})`, Lindström's sharp form `h(N) ≤ N^{1/2} + N^{1/4} + 1`,
  the BFR/O'Bryant/CHO refinements, and Singer's lower bound.
- **fc `30.lean`** (local clone HEAD `356751ee`, re-checked against upstream
  `main` the same day): `erdos_turan` still a `sorry` (line 81) with NO
  `formal_proof` link; `lindstrom` still carries the Palomar link
  `PALOMAR-2026-11-29-000061` (line 88) and is still a `sorry` in fc;
  `singer` still a `sorry` (line 126). The textbook lemmas
  (`elementary_difference_count`, `distinct_sums_card`,
  `erdos_turan_counting`, `lindstrom_weak`) are proved in fc. The fc
  statement matches the problem page.
- **Palomar `PALOMAR-2026-11-29-000061`** (read live via
  `data.palomar-registry.org`): registered, v1, title "Erdos Combinatorial
  Number Theory Formalizations (#1, #30, #329, #350, #470)", source
  `aimer-qz/erdos-406-lean4-certified` @ `b3f9d64`, toolchain v4.36.0. Its
  theorem list contains `PalomarErdos.erdos_30_lindstrom` — the Lindström
  bound — and NO `erdos_turan` asymptotic variant. Its `Erdos30.lean`
  (371 lines, sorry-free, `#print axioms` checked) is the Lean source this
  package adapts. **Do not duplicate the Lindström registration.**

## Novelty verdict

**Not a new theorem.** This is a formalization of the classical
Erdős–Turán (1941) / Lindström (1969) upper bound. The only new formal
content is the `∃ C` asymptotic packaging (`C = 2`) of the already-registered
Lindström bound, re-targeted to the fc `IsSidon` / `maxSidonSubsetCard` API.
Labelled as such in every file and in `formalization.yaml`.

## Proof route

Lindström's counting argument (see `Erdos30.lean` header): order `A` as
`a₀ < … < a_{m−1}`, step bound `k = ⌊N^{1/4}⌋ + 1`. The `T = km − k(k+1)/2`
step-`r` differences (`1 ≤ r ≤ k`) are distinct by the Sidon property, so
`T(T+1)/2 ≤ Σ` of them; telescoping gives `Σ ≤ k(k+1)/2 · N`; hence
`T² ≤ k(k+1)N`, and `m ≤ √N + √N/(2k) + (k+1)/2 ≤ √N + N^{1/4} + 1`.
Then `erdos_turan` follows with `C = 2` since `1 ≤ N^{1/4}` for `N ≥ 1`.

## Files

- `Challenge.lean` — fc-identical statements (`erdos_turan`, `lindstrom`),
  sorry-marked; vendored fc Sidon API. Never imported by `Solution.lean`.
- `Erdos30.lean` — the proof: `sidon_card_le_lindstrom` + `lindstrom`
  (sorry-free goal), adapted from the registered entry (see its header).
- `Solution.lean` — `erdos_turan` from `lindstrom`, `C = 2`.
- `formalization.yaml` — DRAFT Palomar metadata (fill repo/commit on tap).
- `lakefile.toml`, `lean-toolchain` — v4.35.0-rc2, Mathlib v4.35.0-rc2.

## Build

Needs Mathlib v4.35.0-rc2 oleans. Sibling dirs with a built copy:
`~/workspace/erdos-cook/erdos-514`, `erdos-1168`, `erdos-1218-palomar`.
Set up `.lake/packages` by symlinking those packages (same revisions as
`erdos-1168/lake-manifest.json`) and run:

```bash
export PATH="$HOME/.elan/bin:$PATH"
lake build
```

`lake build` (no `--wfail`) tolerates the `sorry` warnings in
`Challenge.lean`; `Solution.lean` / `Erdos30.lean` must be sorry-free.
`#print axioms` at the end of both files is the axiom check.

## What remains (needs Sven's tap — nothing submitted)

1. Build on this cell; fix any v4.36.0 → v4.35.0-rc2 drift (see Build above).
2. Sven's tap → submit a new Palomar entry for `erdos_turan` (the `∃ C`
   variant only — NOT lindstrom), then an fc PR adding the `formal_proof`
   link to `erdos_30.variants.erdos_turan` (per fc `AGENTS.md` / `PROOFS.md`).
3. Singer as second burner only after `erdos_turan` lands: needs perfect
   difference sets, which are NOT in Mathlib — that is the gap. Do not start
   it inside this package.

## Singer (second burner, not started)

`erdos_30.variants.singer`: `∀ ε > 0, ∀ᶠ N, (1 − ε)·√N ≤ h N`.
Route: finite-field perfect difference sets (Singer 1938). Gap: no perfect
difference set API in Mathlib; the construction (projective planes over
`𝔽_q`, `q` prime power) would have to be built from scratch. Status: open,
unlinked, sorry in fc.
