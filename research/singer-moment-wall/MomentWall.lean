import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Exact two-moment wall for the Singer vacancy approach

The weighted atoms here are an abstract occupancy histogram, NOT a
perfect difference set. They match the two exact translation moments
at L = C*q and contain no zero, for C >= 2 and q = 1+(C+1)t, t >= 1.
This refutes an inference from those two moment equalities alone.
The quadratic splitting identity allows intermediate positive counts
to be populated without changing either moment.
-/

namespace Erdos30.SingerMomentWall

open scoped BigOperators

def modulusParameter (c s : ℕ) : ℕ := (c + 3) * (s + 1) + 1

def highWeight (c s : ℕ) : ℕ := (s + 1) * ((c + 3) * s + 3)

def lowWeight (c s : ℕ) : ℕ := (c + 2) * (highWeight c s + 1)

def midWeight (c s : ℕ) : ℕ := (c + 3)^2 * s + c^2 + 5*c + 10

/-- The total number of abstract windows equals q²+q+1. -/
theorem exact_mass (c s : ℕ) :
    lowWeight c s + midWeight c s + highWeight c s =
      (modulusParameter c s)^2 + modulusParameter c s + 1 := by
  unfold lowWeight midWeight highWeight modulusParameter
  ring

/-- The first translation moment equals (q+1)L. -/
theorem exact_first_moment (c s : ℕ) :
    (c+1)*lowWeight c s + (c+2)*midWeight c s +
      (2*(c+2))*highWeight c s =
      (modulusParameter c s + 1) * ((c+2)*modulusParameter c s) := by
  unfold lowWeight midWeight highWeight modulusParameter
  ring

/-- The raw second translation moment equals L²+qL. -/
theorem exact_second_moment (c s : ℕ) :
    (c+1)^2*lowWeight c s + (c+2)^2*midWeight c s +
      (2*(c+2))^2*highWeight c s =
      ((c+2)*modulusParameter c s)^2 +
        modulusParameter c s*((c+2)*modulusParameter c s) := by
  unfold lowWeight midWeight highWeight modulusParameter
  ring

/-- All three support values are positive and at most 2C, with C=c+2. -/
theorem support_bounds (c : ℕ) :
    1 ≤ c+1 ∧ c+1 ≤ 2*(c+2) ∧
    1 ≤ c+2 ∧ c+2 ≤ 2*(c+2) ∧ 1 ≤ 2*(c+2) := by
  omega

/-- Explicit existence in the original parameterization. No geometry,
probability, or asymptotic hypothesis is used in this arithmetic result. -/
theorem no_vacancy_moment_histogram (C t : ℕ)
    (hC : 2 ≤ C) (ht : 1 ≤ t) :
    let q := 1 + (C+1)*t
    let L := C*q
    ∃ a b d : ℕ,
      a+b+d = q^2+q+1 ∧
      (C-1)*a+C*b+(2*C)*d = (q+1)*L ∧
      (C-1)^2*a+C^2*b+(2*C)^2*d = L^2+q*L ∧
      1 ≤ C-1 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℕ, C = c+2 := ⟨C-2, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = s+1 := ⟨t-1, by omega⟩
  have hq : 1 + (c+2+1)*(s+1) = modulusParameter c s := by
    unfold modulusParameter
    ring
  have hl : c+2-1 = c+1 := by omega
  dsimp only
  rw [hq, hl]
  exact ⟨lowWeight c s, midWeight c s, highWeight c s,
    exact_mass c s, exact_first_moment c s, exact_second_moment c s,
    (support_bounds c).1⟩

def quadratic (a b d x : ℤ) : ℤ := a+b*x+d*x^2

/-- Exact moment-preserving splitting. If 0<i<C, all displayed
multiplicities are nonnegative. Apply to 1, x, and x². -/
theorem quadratic_split (C i a b d : ℤ) :
    C*(C+1)*quadratic a b d (C+i) +
        C*i*(C-i)*quadratic a b d (C-1) =
      (C+1)*(i+1)*(C-i)*quadratic a b d C +
        i*(i+1)*quadratic a b d (2*C) := by
  unfold quadratic
  ring

/-- Integer values with zero total defect Σ(x²-x) are binary.
This is the final rigidity step of the written reconstruction bridge. -/
theorem integer_binary_rigidity {ι : Type*} (S : Finset ι) (x : ι → ℤ)
    (h : ∑ j ∈ S, (x j)^2 = ∑ j ∈ S, x j) :
    ∀ j ∈ S, x j = 0 ∨ x j = 1 := by
  have hnonneg : ∀ j ∈ S, 0 ≤ (x j)^2 - x j := by
    intro j _
    have hj : x j ≤ 0 ∨ 1 ≤ x j := by omega
    rcases hj with hj | hj
    · have hp := mul_nonneg (show 0 ≤ -x j by omega) (show 0 ≤ 1-x j by omega)
      nlinarith
    · have hp := mul_nonneg (show 0 ≤ x j by omega) (show 0 ≤ x j-1 by omega)
      nlinarith
  have hs : ∑ j ∈ S, ((x j)^2-x j) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  intro j hj
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hs j hj
  have hp : x j * (x j - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hp with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by omega)

#print axioms Erdos30.SingerMomentWall.exact_mass
#print axioms Erdos30.SingerMomentWall.exact_first_moment
#print axioms Erdos30.SingerMomentWall.exact_second_moment
#print axioms Erdos30.SingerMomentWall.support_bounds
#print axioms Erdos30.SingerMomentWall.no_vacancy_moment_histogram
#print axioms Erdos30.SingerMomentWall.quadratic_split
#print axioms Erdos30.SingerMomentWall.integer_binary_rigidity

end Erdos30.SingerMomentWall
