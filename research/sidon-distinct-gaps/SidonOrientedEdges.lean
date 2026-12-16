import Mathlib.Tactic.Abel
import Mathlib.Data.Set.Basic
import Mathlib.Algebra.Group.Defs

/-!
# Directed differences of a Sidon set are unique

If a Sidon set lies in an additive commutative group, then the map
(a,b) -> a-b is injective on ordered pairs with a != b.

Consequently, any fixed-point-free successor rule on an injective list
of Sidon points yields pairwise distinct oriented edge differences.

This is the exact combinatorial reason consecutive clockwise gaps on a
cyclic Sidon circle are distinct. No finite-field existence is assumed.
-/

namespace CyclicGapBudget

variable {α : Type*} [AddCommGroup α]

def GroupSidon (A : Set α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem oriented_difference_unique {A : Set α}
    (hS : GroupSidon A) {a b c d : α}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hne : a ≠ b) (heq : a - b = c - d) :
    a = c ∧ b = d := by
  have hs : a + d = c + b := by
    calc
      a + d = (a - b) + (b + d) := by abel
      _ = (c - d) + (b + d) := by rw [heq]
      _ = c + b := by abel
  rcases hS a ha d hd c hc b hb hs with h | h
  · exact ⟨h.1, h.2.symm⟩
  · exact False.elim (hne h.1)

theorem oriented_edge_injective {ι : Type*}
    (f : ι → α) (hf : Function.Injective f)
    (succFn : ι → ι) (hfix : ∀ i, succFn i ≠ i)
    (hS : GroupSidon (Set.range f)) :
    Function.Injective (fun i => f (succFn i) - f i) := by
  intro i j heq
  have hne : f (succFn i) ≠ f i := by
    intro h
    exact hfix i (hf h)
  have h := oriented_difference_unique hS
    (Set.mem_range_self (succFn i)) (Set.mem_range_self i)
    (Set.mem_range_self (succFn j)) (Set.mem_range_self j)
    hne heq
  exact hf h.2

#print axioms CyclicGapBudget.oriented_difference_unique
#print axioms CyclicGapBudget.oriented_edge_injective

end CyclicGapBudget
