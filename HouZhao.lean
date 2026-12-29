/-
  Erdős 30 — Hou–Zhao Lemma 2.1 (statement) + assembly target (DRAFT, UNBUILT).

  Lemma 2.1 of Hou–Zhao, arXiv:2607.01169 v3, §2 (vector smoothing lemma),
  stated exactly as in the paper. This file makes NO proof claim: the lemma
  is a `Prop`-valued definition (`vectorSmoothingStatement`), and the final
  bound is a `Prop` (`houZhaoBound`). There is no `sorry` and no extra axiom
  anywhere in this file — the analytic proof is open work, see the gap list
  in `research/HOU-ZHAO-SCOPE.md` §3.

  Gap list for the analytic proof (backwards, by leverage):
  1. Covering claim (6): three-case block-counting (left = convex combination
     of covering constraints q, q+1; right = reflection + kernel symmetry;
     middle = trivial). Needs `N ≥ 2LH`.
  2. Energy upper bound (5): `‖u_r‖² = Σ_d (#pairs, difference d)·C_r(d)`
     by finite double counting (define `u_r` by explicit finite sums over
     `J`; avoid a general convolution API), then Sidon distinctness of
     `Δ(A)` — same argument as `lindstrom_core_ineq` in `Erdos30.lean`.
  3. Cauchy–Schwarz (7): finite-sum version from Mathlib, applied to the
     weighted direct sum.
  4. `‖Q_r‖²` computation (8): block counting, `|J| = N+H−1`, `B_L ∩ B_R = ∅`.
  5. Combination (9): algebra.
  6. A-priori `C(k,2) ≤ N−1`: adapts the difference counting in `Erdos30.lean`.
  7. Choice of `H`, bootstrap, square roots: `Real.rpow`/`Real.sqrt` explicit
     estimates; the long tail.

  Bridge gaps before assembly: (i) paper `F(N)` is over `{0,…,N−1}` while
  repo `h N` is over `{1,…,N}` — translation invariance of `IsSidon` /
  `maxSidonSubsetCard` under `+1` (small, unproved); (ii) `List ℚ`
  certificate data ↔ `Fin`-indexed real hypotheses of
  `vectorSmoothingStatement` (List-sum ↔ Finset-sum bridge + `Rat.cast`).

  Status: written, NOT elaborated; imports are provisional.
-/
import Erdos30
import HouZhaoCert
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter

namespace HouZhao

/-- Lemma 2.1 of Hou–Zhao (arXiv:2607.01169 v3, §2), as a statement.

  Given `R` symmetric probability kernels `p⁽ʳ⁾` on `m` bins, mixing weights
  `λ` summing to 1, and boundary vectors `w⁽ʳ⁾` on `L * m` bins satisfying
  the covering inequalities (1), with `b > 0` (where `a`, `b` are (2)–(3)),
  the Sidon bound `h N ≤ √N + √(ab)·N^{1/4} + C` holds eventually.
  Stated as a `Prop`, not a theorem: the proof is the open analytic work. -/
def vectorSmoothingStatement (R m L : ℕ) (hR : 0 < R) (hm : 0 < m) (hL : 0 < L)
    (p : Fin R → Fin m → ℝ) (lam : Fin R → ℝ) (w : Fin R → Fin (L * m) → ℝ) : Prop :=
  let a : ℝ := (m : ℝ) * ∑ r, lam r * ∑ i, (p r i) ^ 2
  let b : ℝ := 1 + 2 * ((1 / (m : ℝ)) * ∑ r, lam r * ∑ j, (w r j) ^ 2 - (L : ℝ))
  -- Boundary vectors extended by `1` past `L * m`, as in the paper.
  let wExt : Fin R → ℕ → ℝ := fun r j => if h : j < L * m then w r ⟨j, h⟩ else 1
  (∀ r, (∀ i, 0 ≤ p r i) ∧ ∑ i, p r i = 1 ∧ ∀ i, p r i = p r i.rev) →
  (∀ r, 0 ≤ lam r) ∧ ∑ r, lam r = 1 →
  (∀ q ≤ L * m, 1 ≤ ∑ r, lam r * ∑ i, p r i * wExt r (q + i)) →
  0 < b →
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + Real.sqrt (a * b) * (N : ℝ) ^ (4⁻¹ : ℝ) + C

/-- The concrete certificate kernels as real-valued `Fin`-indexed functions. -/
noncomputable def certP : Fin 8 → Fin 32 → ℝ :=
  fun r i => ((kernelList.getD r.val []).getD i.val 0 : ℝ)

/-- The concrete certificate mixing weights as reals. -/
noncomputable def certLam : Fin 8 → ℝ :=
  fun r => ((lambdaList.getD r.val 0 : ℚ) : ℝ)

/-- The concrete certificate boundary vectors as real-valued functions. -/
noncomputable def certW : Fin 8 → Fin 128 → ℝ :=
  fun r j => ((weightList.getD r.val []).getD j.val 0 : ℝ)

/-- The statement that the concrete §4 certificate satisfies the hypotheses
    of Lemma 2.1. UNPROVED — needs the List↔Finset bridge from the checks
    in `HouZhaoCert`. -/
def certificateApplies : Prop :=
  vectorSmoothingStatement 8 32 4 (by norm_num) (by norm_num) (by norm_num)
    certP certLam certW

/-- The Hou–Zhao bound for the concrete certificate:
    `h N ≤ √N + 0.9435·N^{1/4} + C` eventually.
    UNPROVED — follows from `certificateApplies` + Lemma 2.1 + `sqrt_ab_lt`.
    Stated as a `Prop`, not a theorem: no proof claim is made. -/
def houZhaoBound : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (Erdos30.h N : ℝ) ≤ (N : ℝ).sqrt + (9435 / 10000 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C

end HouZhao
