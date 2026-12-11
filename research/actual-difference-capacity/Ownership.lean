import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic

namespace Erdos30Ownership

/-- Exact positive-difference injectivity, the finite Sidon ownership interface. -/
def PositiveDifferenceInjective (A : Finset ℕ) : Prop :=
  Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2)
    {p | p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1}

/-- The exact unordered-sum condition used in the repository's `IsSidon`
definition implies the ownership interface. -/
theorem positiveDifferenceInjective_of_uniqueSums (A : Finset ℕ)
    (h : ∀ a b c d : ℕ, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
      a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    PositiveDifferenceInjective A := by
  intro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  change a ∈ A ∧ b ∈ A ∧ b < a at hp
  change c ∈ A ∧ d ∈ A ∧ d < c at hq
  change a - b = c - d at he
  have hs : a + d = c + b := by omega
  rcases h a d c b hp.1 hq.2.1 hq.1 hp.2.1 hs with h | h
  · exact Prod.ext h.1 h.2.symm
  · omega

/-- Each of two disjoint classes of positive pairs spends a distinct slot in a
common difference bin. The remainder is the actual unowned capacity. -/
theorem ownership_capacity_exact (A I : Finset ℕ) (E M : Finset (ℕ × ℕ))
    (hA : PositiveDifferenceInjective A)
    (hE : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
    (hM : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
    (hdis : Disjoint E M)
    (hEI : E.image (fun p => p.1 - p.2) ⊆ I)
    (hMI : M.image (fun p => p.1 - p.2) ⊆ I) :
    E.card + M.card +
      (I \ (E.image (fun p => p.1 - p.2) ∪ M.image (fun p => p.1 - p.2))).card =
      I.card := by
  classical
  let d : ℕ × ℕ → ℕ := fun p => p.1 - p.2
  have hiE : Set.InjOn d (↑E : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    exact hA (hE x hx) (hE y hy) h
  have hiM : Set.InjOn d (↑M : Set (ℕ × ℕ)) := by
    intro x hx y hy h
    exact hA (hM x hx) (hM y hy) h
  have hdim : Disjoint (E.image d) (M.image d) := by
    rw [Finset.disjoint_left]
    intro z hzE hzM
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hzE
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hzM
    have heq : y = x := hA (hM y hy) (hE x hx) hyx
    exact Finset.disjoint_left.mp hdis hx (heq ▸ hy)
  have hu : E.image d ∪ M.image d ⊆ I := Finset.union_subset hEI hMI
  have hc := Finset.card_sdiff_add_card_eq_card hu
  rw [Finset.card_union_of_disjoint hdim, Finset.card_image_of_injOn hiE,
    Finset.card_image_of_injOn hiM] at hc
  change E.card + M.card + (I \ (E.image d ∪ M.image d)).card = I.card
  omega

/-- In particular, endpoint demand fits in the bin left unused by middle pairs. -/
theorem endpoint_demand_le_middle_capacity (A I : Finset ℕ)
    (E M : Finset (ℕ × ℕ)) (hA : PositiveDifferenceInjective A)
    (hE : ∀ p ∈ E, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
    (hM : ∀ p ∈ M, p.1 ∈ A ∧ p.2 ∈ A ∧ p.2 < p.1)
    (hdis : Disjoint E M)
    (hEI : E.image (fun p => p.1 - p.2) ⊆ I)
    (hMI : M.image (fun p => p.1 - p.2) ⊆ I) :
    E.card ≤ (I \ M.image (fun p => p.1 - p.2)).card := by
  classical
  have h := ownership_capacity_exact A I E M hA hE hM hdis hEI hMI
  have hi : Set.InjOn (fun p : ℕ × ℕ => p.1 - p.2) (↑M : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    exact hA (hM x hx) (hM y hy) hxy
  have hc := Finset.card_sdiff_add_card_eq_card hMI
  rw [Finset.card_image_of_injOn hi] at hc
  omega

#print axioms positiveDifferenceInjective_of_uniqueSums
#print axioms ownership_capacity_exact
#print axioms endpoint_demand_le_middle_capacity

end Erdos30Ownership
