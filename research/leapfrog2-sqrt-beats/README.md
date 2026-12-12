# Leapfrog²: largest Sidon set beats √N infinitely often

**Verdict: proved (classical corollary, Lean PURE).** For every prime
`p`, Bose–Chowla (`Erdos30.exists_sidon_card_prime`, `SingerCore.lean`)
gives a Sidon set of size `p` in `{1, …, p² - 1}`, so

`√(p² - 1) < p ≤ h (p² - 1)`,

hence `∃ᶠ N in atTop, √N < h N`
(`Erdos30.frequently_sqrt_lt_h` in `Leapfrog2.lean`).

## Exact labels / scope

- **PURE Lean:** `sqrt_lt_h_prime_sq_sub_one`, `frequently_sqrt_lt_h`,
  `bose_margin_le`, `singer_margin_of_exists`. Local build
  `lake env lean -DwarningAsError=true Leapfrog2.lean` exit 0
  (toolchain v4.35.0-rc2), zero sorry, `#print axioms` standard three
  (`propext`, `Classical.choice`, `Quot.sound`) for all four.
- **Margin honesty:** Bose margin `p - √(p² - 1) ≤ 1/p` → 0
  (`bose_margin_le`). This does **not** prove `h N ≥ √N + c`
  infinitely often, `√N + ω(1)`, or positive
  `C* = limsup (h N - √N)/N^(1/4)`. On the Leapfrog² scale it gives
  only `C* ≥ 0`.
- **Singer `p + 1` form: conditional interface only.**
  `singer_margin_of_exists`: *if* a Sidon set of size `p + 1` exists in
  `{1, …, p² + p + 1}` then margin over `√N` exceeds `1/3` (tends to
  `1/2`). Hypothesis not discharged here. Provenance/license check
  (Dec 12, 2026): laughingbear `erdos-30-lean` / `erdos-241-lean` are
  Apache-2.0 but prove the Bose–Chowla `p` form (and 241 lower bound),
  not Singer `p + 1`; Hulak–Ramos–de Queiroz arXiv:2605.03274
  formalizes Singer `p + 1` mod `p² + p + 1` but no public
  repository/license was located to vendor from, so nothing was copied.
- Classical mathematics (Singer 1938, Bose–Chowla 1962); formalized
  corollary, not new mathematics, not an Erdős #30 resolution.

## Checker

`check_leapfrog2.py` (PASS `python3` and `python3 -O`): Bose–Chowla
construction brute-verified Sidon for p ∈ {2,3,5,7,11,13}, strict
inequality, margin ≤ 1/p, Singer margin formula > 1/3 (formula only),
boundary `h(3) = 2 > √3`, falsifier margin → 0 at p = 10007.

## Next flip

Discharge the Singer hypothesis in-repo (GF(p³) trace-kernel
construction, own proof) to upgrade margin to `> 1/3` infinitely
often; positive `C*` remains the real Leapfrog² wall.
