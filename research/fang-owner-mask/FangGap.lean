import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt

/-! Scalar bridge for the normalized missing-moment gap (Fang, Theorem 2.4).
The input inequality is a premise, not an imported or certified Sidon result. -/
namespace FangGap

noncomputable def ceiling : ℝ := 2 * Real.sqrt 2 / 3

theorem ceiling_fourth : 27 * ceiling ^ 4 = (256 : ℝ) / 12 := by
  unfold ceiling
  calc
    27 * (2 * Real.sqrt 2 / 3) ^ 4 =
        27 * (4 / 9 * (Real.sqrt 2) ^ 2) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

theorem ceiling_bounds : 0 ≤ ceiling ∧ ceiling ≤ 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn := Real.sqrt_nonneg (2 : ℝ)
  unfold ceiling
  constructor
  · positivity
  · nlinarith [sq_nonneg (Real.sqrt 2 - 1)]

/-- A uniform normalized moment gap yields an explicit coefficient gap. -/
theorem coefficient_gap (x M δ : ℝ) (hx : 0 ≤ x)
    (hm : 27 * x ^ 4 ≤ 256 * M)
    (hgap : M ≤ 1 / 12 - δ) :
    x ≤ ceiling - (64 / 27) * δ := by
  obtain ⟨hc0, hc1⟩ := ceiling_bounds
  have hc4 := ceiling_fourth
  have hxc : x ≤ ceiling := by
    by_contra! h
    have hp : ceiling ^ 4 < x ^ 4 := by gcongr
    linarith
  have hx1 : x ≤ 1 := hxc.trans hc1
  have h1 : ceiling ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr
  have h2 : ceiling ^ 2 * x ≤ (1 : ℝ) ^ 2 * 1 := by gcongr
  have h3 : ceiling * x ^ 2 ≤ (1 : ℝ) * 1 ^ 2 := by gcongr
  have h4 : x ^ 3 ≤ (1 : ℝ) ^ 3 := by gcongr
  have hsum : ceiling ^ 3 + ceiling ^ 2 * x + ceiling * x ^ 2 + x ^ 3 ≤ 4 := by
    norm_num at h1 h2 h3 h4
    linarith
  have hprod := mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hxc)
  have heq : (ceiling - x) *
      (ceiling ^ 3 + ceiling ^ 2 * x + ceiling * x ^ 2 + x ^ 3) =
      ceiling ^ 4 - x ^ 4 := by ring
  rw [heq] at hprod
  linarith

/-- Only the potentially dangerous excess regime needs a uniform moment gap. -/
theorem coefficient_gap_near_ceiling (x M δ : ℝ) (hx : 0 ≤ x)
    (hδ : 0 < δ) (hm : 27 * x ^ 4 ≤ 256 * M)
    (hgap : ceiling - δ ≤ x → M ≤ 1 / 12 - δ) :
    x ≤ ceiling - δ := by
  by_contra! h
  have hc := coefficient_gap x M δ hx hm (hgap h.le)
  linarith

/-- The finite rounding error must be budgeted before transferring the gap. -/
theorem coefficient_gap_with_rounding (x M δ r : ℝ)
    (hδ : 0 < δ) (hr : r ≤ δ)
    (hm : 27 * (max 0 (x - r)) ^ 4 ≤ 256 * M)
    (hgap : ceiling - δ ≤ x → M ≤ 1 / 12 - δ) :
    x ≤ ceiling - δ := by
  by_contra! h
  have hc := coefficient_gap (max 0 (x - r)) M δ (le_max_left _ _) hm (hgap h.le)
  have hy : x - r ≤ max 0 (x - r) := le_max_right _ _
  linarith

#print axioms coefficient_gap_with_rounding
#print axioms ceiling_fourth
#print axioms ceiling_bounds
#print axioms coefficient_gap
#print axioms coefficient_gap_near_ceiling

end FangGap
