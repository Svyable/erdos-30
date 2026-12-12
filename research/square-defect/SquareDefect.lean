/-
Erdos 30: square-defect adapter. Only the algebraic transfers are unconditional.
A universal Sidon square budget is an explicitly undischarged hypothesis.
No new upper bound and no resolution of problem 30 is claimed.
-/
import Erdos30

namespace Erdos30

theorem square_error_factorization (N : ℕ) :
    |(h N : ℝ) ^ 2 - (N : ℝ)| =
      |(h N : ℝ) - Real.sqrt N| * ((h N : ℝ) + Real.sqrt N) := by
  have hs : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
    Real.sq_sqrt (by positivity)
  calc
    |(h N : ℝ) ^ 2 - (N : ℝ)| =
        |((h N : ℝ) - Real.sqrt N) * ((h N : ℝ) + Real.sqrt N)| := by
          congr 1
          nlinarith
    _ = _ := by
      have hsnonneg : 0 ≤ (h N : ℝ) + Real.sqrt N := by positivity
      rw [abs_mul, abs_of_nonneg hsnonneg]

theorem linear_error_times_root_le_square_error (N : ℕ) :
    |(h N : ℝ) - Real.sqrt N| * Real.sqrt N ≤
      |(h N : ℝ) ^ 2 - (N : ℝ)| := by
  rw [square_error_factorization]
  have hle : Real.sqrt (N : ℝ) ≤ (h N : ℝ) + Real.sqrt N := by
    have hh : (0 : ℝ) ≤ (h N : ℝ) := Nat.cast_nonneg _
    linarith
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg _)

theorem linear_error_of_square_error (N : ℕ) (hN : 0 < N)
    {E : ℝ} (hsq : |(h N : ℝ) ^ 2 - (N : ℝ)| ≤ E) :
    |(h N : ℝ) - Real.sqrt N| ≤ E / Real.sqrt N := by
  have hspos : 0 < Real.sqrt (N : ℝ) :=
    Real.sqrt_pos.2 (by exact_mod_cast hN)
  exact (le_div_iff₀ hspos).mpr
    ((linear_error_times_root_le_square_error N).trans hsq)

/-- Algebraic kernel: a square upper budget E gives linear budget E/y. -/
theorem square_budget_to_linear {x y E : ℝ}
    (hx : 0 ≤ x) (hy : 0 < y) (hE : 0 ≤ E)
    (hsq : x ^ 2 ≤ y ^ 2 + E) : x ≤ y + E / y := by
  by_cases hxy : x ≤ y
  · have : 0 ≤ E / y := div_nonneg hE (le_of_lt hy)
    linarith
  · have hyx : y < x := lt_of_not_ge hxy
    have hprod : 0 ≤ x * (x - y) :=
      mul_nonneg hx (sub_nonneg.mpr (le_of_lt hyx))
    have hcost : y * (x - y) ≤ E := by nlinarith
    have hquot : x - y ≤ E / y :=
      (le_div_iff₀ hy).mpr (by nlinarith)
    linarith

/-- Finite exact transfer: assume a square budget for EVERY genuine Sidon
A in [1,N], derive the corresponding upper bound for the actual maximum h. -/
theorem universal_square_budget_to_h (N : ℕ) (hN : 0 < N)
    {E : ℝ} (hE : 0 ≤ E)
    (hgeometry : ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      IsSidon (A : Set ℕ) → (A.card : ℝ) ^ 2 ≤ (N : ℝ) + E) :
    (h N : ℝ) ≤ Real.sqrt N + E / Real.sqrt N := by
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hcard : (h N : ℝ) ^ 2 ≤ (N : ℝ) + E := by
    by_cases hzero : h N = 0
    · simp only [hzero, Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
      positivity
    · have hpos : 0 < h N := Nat.pos_of_ne_zero hzero
      obtain ⟨A, hA, hAcard, hS⟩ :=
        (Finset.le_maxSidonSubsetCard_iff (h N) hpos (Finset.Icc 1 N)).mp le_rfl
      simpa [hAcard] using hgeometry A hA hS
  exact square_budget_to_linear (Nat.cast_nonneg _) hs hE (by rw [hsq]; exact hcard)

#print axioms Erdos30.square_error_factorization
#print axioms Erdos30.linear_error_times_root_le_square_error
#print axioms Erdos30.linear_error_of_square_error
#print axioms Erdos30.square_budget_to_linear
#print axioms Erdos30.universal_square_budget_to_h
end Erdos30
