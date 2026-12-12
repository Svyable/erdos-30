# Erdős #153 — Bendkule certificate audit + Lean closure core

**Verdict:** Bendkule bound = CLAIM (written + Sven exact matrix replay,
unrefereed). Checker, soundness, window-stability finite inequalities,
and elementary baseline below = PURE Lean (standard axioms, zero sorry,
exact-head CI). Not divergence, not #30 improvement, not
submission-ready, no resolution claimed.

## Claim audited

Bendkule, aiXiv:2612.03871v2 (2026-12-11, AI-assisted, unrefereed):
for `f(n)` = min over `n`-element Sidon sets of mean squared sumset
gap, `liminf f(n) ≥ 78553515076/2804263935 = 28.0121689316… > 28`,
via sliding-window L² Sidon stability + exact rational degree-120
Legendre–Hankel PD certificate (even/odd blocks, weighted Gershgorin
margins 97.07× / 112.57× claimed), plus explicit finite-n
near-extremal inequality complementing Yu (aiXiv:2612.00136).

**Baseline correction (2026-12-11):** the elementary baseline is **4**,
not 16 (an earlier draft's "+75% over classical 16" was wrong).
Mean gap of a Sidon sumset is asymptotically ≥ 2 (range ≥ n²−n over
n(n+1)/2 gaps), so mean squared gap ≥ 4 by Cauchy–Schwarz. The
claimed constant is > 7× the elementary baseline. Finite forms are
Lean-proved: `mean_sq_ge_four_of_mean_ge_two`,
`elementary_gap_bound_with_error`, `bendkuleConstant_gt_seven_mul_four`.

Sven's independent rebuild (2026-12-11 21:34 CST): both rational
matrix certificates rebuilt and passed, exact fraction checks out.
Written reduction + exact matrix replay, not Lean — reported here,
not re-claimed.

## PURE Lean in this closure (`BendkuleCore.lean`, `Gershgorin.lean`)

- Exact constant: `> 28`, margin `34124896/2804263935`, bracket
  `28.0121689 < c < 28.0121690`, `c > 7·4`.
- Window-count L²; **window-stability finite inequalities**:
  variance identity `∑(x−μ)² = ∑x² − (∑x)²/card`
  (`window_variance_identity`), energy-excess ⇒ deviation bound
  (`window_stability_of_energy_excess`), finite Chebyshev bad-window
  count (`bad_windows_mul_sq_le`). These are the finite inequalities
  the analytic stability step must feed; deriving the energy excess
  from Sidon structure remains the written CLAIM.
- Hankel moment form PSD (sum of squares); certificate interface
  `F = c + Q, Q ≥ 0 ⇒ F ≥ c` (conditional).
- **Reflected integer Gershgorin checker** (`Gershgorin.lean`):
  `gershgorinCheck` is core-computable `Bool` arithmetic on `ℤ`
  (symmetry + positive weights + strictly positive integer margins;
  no rationals, avoiding the Rat-irreducibility kernel trap), and
  `gershgorinCheck_sound` proves a passing check ⇒ the real
  quadratic form is positive definite (weighted AM–GM reassembly,
  `quadForm_pos_of_margins`). Vendor rational data enters scaled by
  a common denominator as `Fin n → Fin n → ℤ`; closure per block is
  one kernel `decide`.
- QA controls, Lean `decide` + exact `replay.py` mirror: positive
  control passes; falsifier (off-diagonal swamps diagonal),
  boundary margin exactly 0, zero weight, and asymmetric matrix all
  reject; margin exactly 1 passes in replay; 100 random diagonally
  dominant integer matrices pass and a planted huge off-diagonal
  breaks each; vendor-format JSON ingestion tested on a passing and
  a rejecting block.

## Residual — exactly what is NOT closed

1. Analytic reduction: sliding-window L² stability ⇒ decomposition
   `F = c + Q` with `Q` the degree-120 Hankel form and the Bendkule
   constant. Written only (CLAIM). The finite stability inequalities
   above do not supply the Sidon-side energy excess.
2. Degree-120 matrices: **not vendored** — data not available to this
   pass (searched workspace + web 2026-12-11; `verify_erdos_153.py`
   not found). Sven's replay stands as reported. Next flip is now
   mechanical: drop the two blocks in as integer matrices, one
   `by decide` each into `gershgorinCheck_sound` (kernel cost at
   n=120 with large entries is the open practical question; if
   `decide` is too slow, a reflected `Array`-based checker with the
   same soundness statement is the fallback — status earned then,
   not now).
3. Novelty/priority vs Yu: not audited.
4. Divergence for #153: untouched. #30: no coefficient, no ε/δ.

## Bridge to Sidon #30

Same finite shape as anchored windows (PR #36): location-sensitive
window count priced by a finite polynomial certificate. Bendkule's
certificate is translation-invariant (sumset gaps, no endpoint
anchor) — exactly the class Sven's Joint-2 shortcut kill shows is
blind for #30's middle. So the bridge is the *certificate machinery*
(window count → Hankel/Gershgorin finite check, now with a reflected
checker whose soundness is PURE), not the statistic: clone the
checker plan into anchored-window budgets, status earned per closure.
Promotion test: anchored statistic `J(A,S,W)` lower bound via a
finite PSD certificate that beats the naive `|S|·W` budget at
profile-realistic demand — falsifier is the homometric witness family
saturating every such certificate.
