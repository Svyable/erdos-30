import AnchoredWindow
import SharperBudget
import ThresholdBudget
import MiddleBudget
import Mechanism

set_option warningAsError true
set_option autoImplicit false

namespace SidonDefinitionAudit

/-- The four original finite modules now have the nonvacuous definition
used by the assembled mechanism. These are definitional bridges. -/
theorem anchored_matches (A : Finset ℤ) :
    Joint2Anchored.IsSidonDiff A ↔ SidonMechanism.IsSidonDiff A := Iff.rfl
theorem sharp_matches (A : Finset ℤ) :
    Joint2AnchoredSharp.IsSidonDiff A ↔ SidonMechanism.IsSidonDiff A := Iff.rfl
theorem threshold_matches (A : Finset ℤ) :
    Joint2BudgetThreshold.IsSidonDiff A ↔ SidonMechanism.IsSidonDiff A := Iff.rfl
theorem middle_matches (A : Finset ℤ) :
    Joint2Middle.IsSidonDiff A ↔ SidonMechanism.IsSidonDiff A := Iff.rfl

/-- Difference uniqueness includes the zero-difference case and agrees
with unordered sum uniqueness on the same integer set. -/
theorem difference_iff_sum (A : Finset ℤ) :
    SidonMechanism.IsSidonDiff A ↔
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by
  constructor
  · intro h a ha b hb c hc d hd he
    have hh := h a ha c hc d hd b hb (by omega)
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inr ⟨h₁,h₂.symm⟩
    · exact Or.inl ⟨h₁,h₂.symm⟩
  · intro h a ha b hb c hc d hd he
    have hh := h a ha d hd c hc b hb (by omega)
    rcases hh with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · exact Or.inl ⟨h₁,h₂.symm⟩
    · exact Or.inr ⟨h₁,h₂.symm⟩

/-- The previous second disjunct collapses every admissible set to at
most one element. This records the error without using it as a premise
of any corrected bound. -/
theorem historical_condition_forces_equal {A : Finset ℤ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a-b=c-d → (a=c ∧ b=d) ∨ (a=d ∧ b=c))
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : x=y := by
  have hh := h x hx x hx y hy y hy (by omega)
  rcases hh with ⟨h₁,_⟩ | ⟨h₁,_⟩ <;> exact h₁

/-- One six-point Sidon set satisfies all four corrected hypotheses. -/
theorem six_point_control :
    Joint2Anchored.IsSidonDiff SidonMechanism.exA ∧
    Joint2AnchoredSharp.IsSidonDiff SidonMechanism.exA ∧
    Joint2BudgetThreshold.IsSidonDiff SidonMechanism.exA ∧
    Joint2Middle.IsSidonDiff SidonMechanism.exA := by
  have h := SidonMechanism.isSidonDiff_exA
  exact ⟨h,h,h,h⟩

/-- Repeated positive differences remain forbidden after the repair. -/
theorem arithmetic_progression_rejected :
    ¬ SidonMechanism.IsSidonDiff ({0,1,2} : Finset ℤ) := by
  intro h
  have hh := h 1 (by simp) 0 (by simp) 2 (by simp) 1 (by simp) (by norm_num)
  omega

/-- Two different zero-difference pairs are allowed in a genuine
six-point Sidon set; the historical condition rejects the same input. -/
theorem historical_condition_rejects_control :
    ¬ (∀ a ∈ SidonMechanism.exA, ∀ b ∈ SidonMechanism.exA,
      ∀ c ∈ SidonMechanism.exA, ∀ d ∈ SidonMechanism.exA,
      a-b=c-d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) := by
  intro h
  have hh := historical_condition_forces_equal h
    (x:=0) (y:=1) (by decide) (by decide)
  omega

#print axioms anchored_matches
#print axioms sharp_matches
#print axioms threshold_matches
#print axioms middle_matches
#print axioms difference_iff_sum
#print axioms historical_condition_forces_equal
#print axioms six_point_control
#print axioms arithmetic_progression_rejected
#print axioms historical_condition_rejects_control

end SidonDefinitionAudit
