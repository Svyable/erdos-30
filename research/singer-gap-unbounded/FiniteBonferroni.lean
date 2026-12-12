import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# Finite Bonferroni vacancy certificate for Singer windows

This is a classical finite inclusion-exclusion inequality, *not* a novel
theorem. It is a weaker, finite bridge than assuming convergence of all
Poisson factorial moments: for each desired window length it suffices to
prove positivity of one **odd signed truncated binomial moment**.

Application interface:
* S is the finite set of unit-dilation/translation parameters.
* count ω is the count of Singer points in the chosen window.
* If the odd truncated signed moment is positive, some window is empty.
* No positive-moment hypothesis is proved for Singer sets here.

The resulting empty interval needs the separate cyclic gap-to-Sidon
transfer already available in the literature. No convergence axiom,
independence assumption, or new distribution theorem is smuggled in.
-/

open Finset

namespace Erdos30

/-- Pointwise odd Bonferroni truncations are nonpositive when a window
contains at least one point. -/
theorem odd_choose_partial_nonpos (n r : ℕ) (hn : 0 < n) :
    (∑ j ∈ Finset.range (2*r+2), ((-1)^j * n.choose j : ℤ)) ≤ 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hi : 2 * r + 2 = (2 * r + 1) + 1 := by omega
  rw [hi, Int.alternating_sum_range_choose_eq_choose]
  have hodd : (-1 : ℤ) ^ (2*r+1) = -1 := by
    simp [pow_add, pow_mul]
  rw [hodd]
  exact neg_nonpos.mpr (by exact_mod_cast (Nat.zero_le (k.choose (2*r+1))))

/-- A finite, signed binomial-moment certificate of an empty window.
The premise is the complete missing incidence estimate; this theorem
only converts that positive moment into a genuine witness. -/
theorem finite_bonferroni_vacancy
    {Ω : Type*} [DecidableEq Ω] (S : Finset Ω) (count : Ω → ℕ) (r : ℕ)
    (hpos : (0 : ℤ) <
      ∑ ω ∈ S, ∑ j ∈ Finset.range (2*r+2),
        ((-1)^j * (count ω).choose j : ℤ)) :
    ∃ ω ∈ S, count ω = 0 := by
  classical
  by_contra h
  push_neg at h
  have hn : ∀ ω ∈ S, 0 < count ω := by
    intro ω hω
    exact Nat.pos_of_ne_zero (h ω hω)
  have hsum : (∑ ω ∈ S, ∑ j ∈ Finset.range (2*r+2),
      ((-1)^j * (count ω).choose j : ℤ)) ≤ 0 := by
    exact Finset.sum_nonpos (fun ω hω => odd_choose_partial_nonpos (count ω) r (hn ω hω))
  omega

#print axioms Erdos30.odd_choose_partial_nonpos
#print axioms Erdos30.finite_bonferroni_vacancy

end Erdos30
