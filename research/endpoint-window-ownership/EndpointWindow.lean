import Lean.Elab.Tactic.Omega

/-! Exact ownership counting for Sidon short differences, with no Mathlib
build dependency. Lists of distinct distances represent finite windows. -/
namespace EndpointWindow

def Sidon (A : List Nat) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def realized (A : List Nat) (d : Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = d

def internal (A : List Nat) (owner : Nat → Nat) (d : Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = d ∧ owner a = owner b

def cross (A : List Nat) (owner : Nat → Nat) (d : Nat) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b - a = d ∧ owner a ≠ owner b

/-- Positive differences have unique ordered owners. -/
theorem positive_gap_unique (A : List Nat) (hS : Sidon A)
    {a b c d : Nat} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) (he : b - a = d - c) : a = c ∧ b = d := by
  have h := hS b hb c hc d hd a ha (by omega)
  cases h with
  | inl h => exact ⟨h.2.symm, h.1⟩
  | inr h => omega

theorem realized_iff (A : List Nat) (owner : Nat → Nat) (d : Nat) :
    realized A d ↔ internal A owner d ∨ cross A owner d := by
  constructor
  · intro h
    rcases h with ⟨a, ha, b, hb, hab, he⟩
    by_cases hO : owner a = owner b
    · exact Or.inl ⟨a, ha, b, hb, hab, he, hO⟩
    · exact Or.inr ⟨a, ha, b, hb, hab, he, hO⟩
  · intro h
    rcases h with ⟨a, ha, b, hb, hab, he, _⟩ | ⟨a, ha, b, hb, hab, he, _⟩
    · exact ⟨a, ha, b, hb, hab, he⟩
    · exact ⟨a, ha, b, hb, hab, he⟩

/-- The two owner classes cannot share a realized positive difference. -/
theorem no_mixed (A : List Nat) (owner : Nat → Nat) (d : Nat) (hS : Sidon A) :
    ¬ (internal A owner d ∧ cross A owner d) := by
  intro h
  rcases h with ⟨⟨a, ha, b, hb, hab, he, hO⟩, ⟨c, hc, e, heA, hce, he', hO'⟩⟩
  have hEq := positive_gap_unique A hS ha hb hc heA hab hce (he.trans he'.symm)
  rw [← hEq.1, ← hEq.2] at hO'
  exact hO' hO

/-- Strict holes are exactly global holes or cross-owned differences. -/
theorem strict_partition (A : List Nat) (owner : Nat → Nat) (d : Nat) (hS : Sidon A) :
    ¬ internal A owner d ↔ (¬ realized A d ∨ cross A owner d) := by
  constructor
  · intro h
    by_cases hr : realized A d
    · cases (realized_iff A owner d).mp hr with
      | inl hi => exact False.elim (h hi)
      | inr hc => exact Or.inr hc
    · exact Or.inl hr
  · intro h hi
    cases h with
    | inl hr => exact hr ((realized_iff A owner d).mpr (Or.inl hi))
    | inr hc => exact no_mixed A owner d hS ⟨hi, hc⟩

noncomputable def indicator (P : Prop) : Nat :=
  @ite Nat P (Classical.propDecidable P) 1 0

noncomputable def tally (P : Nat → Prop) : List Nat → Nat
  | [] => 0
  | d :: ds => indicator (P d) + tally P ds

/-- Exact counting bridge, for any window of distances (e.g. [1,...,H]).
No independence assumption is needed; actual Sidon uniqueness is essential. -/
theorem strict_count (A : List Nat) (owner : Nat → Nat) (hS : Sidon A)
    (ds : List Nat) :
    tally (fun d => ¬ internal A owner d) ds =
      tally (fun d => ¬ realized A d) ds + tally (cross A owner) ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    by_cases hr : realized A d
    · by_cases hc : cross A owner d
      · have hi : ¬ internal A owner d := fun hi => no_mixed A owner d hS ⟨hi, hc⟩
        simp [tally, indicator, hi, hr, hc, ih]
        omega
      · have hi : internal A owner d := by
          cases (realized_iff A owner d).mp hr with
          | inl h => exact h
          | inr h => exact False.elim (hc h)
        simp [tally, indicator, hi, hr, hc, ih]
    · have hi : ¬ internal A owner d :=
        fun hi => hr ((realized_iff A owner d).mpr (Or.inl hi))
      have hc : ¬ cross A owner d :=
        fun hc => hr ((realized_iff A owner d).mpr (Or.inr hc))
      simp [tally, indicator, hi, hr, hc, ih, Nat.add_assoc]

/-- Every cross-owned distance consumes one unit of the strict budget. -/
theorem cross_le_strict (A : List Nat) (owner : Nat → Nat) (hS : Sidon A)
    (ds : List Nat) :
    tally (cross A owner) ds ≤ tally (fun d => ¬ internal A owner d) ds := by
  rw [strict_count A owner hS ds]
  omega

#print axioms cross_le_strict
#print axioms positive_gap_unique
#print axioms realized_iff
#print axioms no_mixed
#print axioms strict_partition
#print axioms strict_count

end EndpointWindow
