import Mathlib

/-! Integer occupancy improves the continuous second-moment bound on each bin.
The certificate applies to actual fiber sizes; it does not assert any asymptotic gap. -/

open scoped BigOperators

namespace SidonIntegralCapacity

/-- The secant line to the square at consecutive integers lies below the square
at every integer. -/
theorem integer_secant (k x : ℤ) : (2*k+1)*x ≤ x^2 + k*(k+1) := by
  have h : 0 ≤ (x-k)*(x-k-1) := by
    by_cases h : k+1 ≤ x
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  nlinarith only [h]

/-- Every occupied slot pays the constant term just once; empty slots pay zero. -/
theorem integer_fiber_capacity {α : Type*} (J : Finset α) (f : α → ℤ) (k : ℤ) :
    (2*k+1) * (∑ y ∈ J, f y) - (∑ y ∈ J, (f y)^2)
      ≤ ((J.filter (fun y => f y ≠ 0)).card : ℤ) * (k*(k+1)) := by
  classical
  have hpoint : ∀ y ∈ J,
      (2*k+1)*f y - (f y)^2 ≤ if f y ≠ 0 then k*(k+1) else 0 := by
    intro y _
    by_cases h : f y ≠ 0
    · calc
        _ ≤ k*(k+1) := by linarith only [integer_secant k (f y)]
        _ = _ := by simp [h]
    · have hz : f y = 0 := by simpa using h
      simp [hz]
  have h := Finset.sum_le_sum hpoint
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at h
  exact h

/-- Local multipliers can be chosen independently before summing over bins. -/
theorem integer_capacity_combined {α β : Type*} (B : Finset β) (J : β → Finset α)
    (f : β → α → ℤ) (k : β → ℤ) :
    (∑ b ∈ B, ((2*k b+1) * (∑ y ∈ J b, f b y) - (∑ y ∈ J b, (f b y)^2)))
      ≤ ∑ b ∈ B, (((J b).filter (fun y => f b y ≠ 0)).card : ℤ) * (k b*(k b+1)) := by
  apply Finset.sum_le_sum
  intro b _
  exact integer_fiber_capacity (J b) (f b) (k b)

/-- The aggregate secant can strictly beat rounding the Cauchy bound.
For 100 marks with square mass 120, Cauchy permits 84 occupied slots,
but the integer secant requires at least 90. -/
theorem strict_improvement_example :
    (100 : ℤ)^2 ≤ 84*120 ∧
    (∀ h : ℤ, (2*(1 : ℤ)+1)*100-120 ≤ h*(1*(1+1)) → 90 ≤ h) := by
  constructor
  · norm_num
  · intro h hh
    omega

#print axioms integer_secant
#print axioms integer_fiber_capacity
#print axioms integer_capacity_combined
#print axioms strict_improvement_example

end SidonIntegralCapacity
