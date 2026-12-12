import OwnerTransversal

namespace OwnerTransversal

/-- Positive control with three elements; diagonal sums are allowed. -/
theorem three_point_sidon : IsSidonDiff ({0, 1, 3} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab he
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl <;> omega

theorem three_point_sidon_sum :
    IsSidonSum ({0, 1, 3} : Finset ℤ) :=
  isSidonDiff_iff_isSidonSum.mp three_point_sidon

/-- Repeated positive differences invalidate an arithmetic progression. -/
theorem arithmetic_progression_not_sidon :
    ¬ IsSidonDiff ({0, 1, 2} : Finset ℤ) := by
  intro h
  have h' := h 1 (by simp) 0 (by simp) 2 (by simp) 1 (by simp)
    (by decide) (by decide)
  omega

/-- Perturb the good set by adjoining 2; the sum collision 0+2=1+1
must remain visible to the repaired definition. -/
theorem perturbed_set_not_sidon :
    ¬ IsSidonSum ({0, 1, 2, 3} : Finset ℤ) := by
  intro h
  have h' := h 0 (by simp) 2 (by simp) 1 (by simp) 1 (by simp) (by decide)
  omega

theorem two_points_refute_legacy :
    ¬ (∀ a ∈ ({0, 1} : Finset ℤ), ∀ b ∈ ({0, 1} : Finset ℤ),
      ∀ c ∈ ({0, 1} : Finset ℤ), ∀ d ∈ ({0, 1} : Finset ℤ),
      a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  intro h
  have h' := legacy_difference_iff_subsingleton.mp h 0 (by simp) 1 (by simp)
  omega

end OwnerTransversal

#print axioms OwnerTransversal.three_point_sidon
#print axioms OwnerTransversal.three_point_sidon_sum
#print axioms OwnerTransversal.arithmetic_progression_not_sidon
#print axioms OwnerTransversal.perturbed_set_not_sidon
#print axioms OwnerTransversal.two_points_refute_legacy
