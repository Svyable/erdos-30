import Mathlib.Tactic

/-!
# Erdős #153 — Bendkule certificate core (audit formalization)

Source claim (aiXiv:2612.03871v2, Bendkule, AI-assisted, unrefereed):
for `f(n)` the minimum, over `n`-element Sidon sets, of the mean squared
gap between consecutive elements of the sumset,

  `liminf f(n) ≥ 78553515076 / 2804263935 = 28.0121689316… > 28`,

via sliding-window `L²` Sidon stability feeding an exact rational
degree-120 Legendre–Hankel positive-definite certificate
(even/odd blocks, weighted Gershgorin margins).

Sven's independent rebuild (2026-12-11): both rational matrix
certificates replayed, exact fraction checks out. Written reduction +
exact matrix replay, **not Lean** — this file formalizes only the
reusable core interface, not the analytic reduction:

1. the exact constant and its decimal bracket;
2. the window-count `L²` inequality (Cauchy–Schwarz on window counts),
   the finite inequality every sliding-window stability argument starts
   from;
3. Hankel moment forms are PSD: a quadratic form whose coefficients
   are moments of a nonnegative discrete measure is a sum of squares.
   This is the shape a Legendre–Hankel certificate must instantiate —
   positivity of the certificate matrix is exactly what turns the
   window-count bound into a number;
4. the certificate interface: objective ≥ constant + (PSD form)
   implies objective ≥ constant. The analytic work (window stability
   ⇒ such a decomposition with the Bendkule constant) is the written,
   unformalized part.

Bridge to #30: same finite shape as the anchored-window statistic
(`research/joint2-anchored-windows`, PR #36) — a location-sensitive
window count bounded below/above by a finite polynomial certificate.
Clone inherits the plan, never the status: nothing here improves #30,
proves #153 divergence, or certifies Bendkule's reduction.
-/

namespace Erdos153Bendkule

open Finset

/-- The claimed Bendkule constant for Erdős #153. -/
noncomputable def bendkuleConstant : ℚ := 78553515076 / 2804263935

/-- The constant beats the classical Cauchy–Schwarz constant 16 and
the round threshold 28, with exact rational margin. -/
theorem bendkuleConstant_gt_28 : 28 < bendkuleConstant := by
  unfold bendkuleConstant
  norm_num

/-- Exact margin over 28. -/
theorem bendkuleConstant_sub_28 :
    bendkuleConstant - 28 = 34124896 / 2804263935 := by
  unfold bendkuleConstant
  norm_num

/-- Decimal bracket `28.0121689 < c < 28.0121690`, exact. -/
theorem bendkuleConstant_bracket :
    (280121689 : ℚ) / 10000000 < bendkuleConstant ∧
    bendkuleConstant < (280121690 : ℚ) / 10000000 := by
  unfold bendkuleConstant
  constructor <;> norm_num

/-- Window-count `L²` bound: for counts `x i` over a finite family of
windows, `(∑ x)² ≤ (#windows) · ∑ x²`. Equality iff all counts equal;
the deficit `∑ x² − (∑ x)²/#windows` is the stability quantity a
sliding-window argument prices. -/
theorem window_count_L2 {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    (∑ i ∈ s, x i) ^ 2 ≤ s.card * ∑ i ∈ s, (x i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) x
  simpa using h

/-- Hankel moment forms are positive semidefinite. If the coefficient
sequence `m k = ∑ t ∈ T, w t * (y t) ^ k` is the moment sequence of a
nonnegative discrete measure, then for every coefficient vector `c`
the Hankel quadratic form `∑ i, ∑ j, c i * c j * m (i + j)` is
nonnegative — it is a weighted sum of squares
`∑ t, w t * (∑ i, c i * (y t) ^ i) ^ 2`. -/
theorem hankel_moment_form_nonneg {τ : Type*} (s : Finset ℕ) (T : Finset τ)
    (w : τ → ℝ) (hw : ∀ t ∈ T, 0 ≤ w t) (y : τ → ℝ) (c : ℕ → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
      (∑ t ∈ T, w t * (y t) ^ (i + j)) := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s, c i * c j *
        (∑ t ∈ T, w t * (y t) ^ (i + j)))
      = ∑ t ∈ T, w t * (∑ i ∈ s, c i * (y t) ^ i) ^ 2 := by
    have step1 : (∑ i ∈ s, ∑ j ∈ s, c i * c j *
          (∑ t ∈ T, w t * (y t) ^ (i + j)))
        = ∑ i ∈ s, ∑ t ∈ T, ∑ j ∈ s,
            w t * (c i * (y t) ^ i) * (c j * (y t) ^ j) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_add]
      ring
    rw [step1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hswap]
  apply Finset.sum_nonneg
  intro t ht
  exact mul_nonneg (hw t ht) (sq_nonneg _)

/-- Certificate interface: if an objective `F` decomposes as a constant
plus a nonnegative (certificate) form, the constant is a lower bound.
Instantiating this with the Bendkule constant is exactly the written
analytic reduction; this lemma certifies no part of that reduction. -/
theorem bound_of_certificate {F c Q : ℝ} (hQ : 0 ≤ Q) (h : F = c + Q) :
    c ≤ F := by linarith

/-- The interface at the Bendkule constant, conditional on the written
decomposition `F = bendkuleConstant + Q` with `Q ≥ 0` supplied by the
window-stability + Hankel-certificate argument. -/
theorem bendkule_bound_of_decomposition {F Q : ℝ} (hQ : 0 ≤ Q)
    (h : F = (bendkuleConstant : ℝ) + Q) :
    (bendkuleConstant : ℝ) ≤ F :=
  bound_of_certificate hQ h

#print axioms bendkuleConstant_gt_28
#print axioms window_count_L2
#print axioms hankel_moment_form_nonneg
#print axioms bendkule_bound_of_decomposition

end Erdos153Bendkule
