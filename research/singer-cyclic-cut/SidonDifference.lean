import Erdos30
import Mathlib.Tactic.Abel

/-!
# Unordered-sum Sidon implies nonzero oriented-difference uniqueness

A crucial definition bridge: unlike the historical degenerate
`a - a = b - b` variant, the nonzero assumption allows genuine Sidon
sets of arbitrary size. Same-set membership is explicit, and the two
Orientations cannot silently be exchanged.
-/

namespace Erdos30.CyclicCut

/-- If `b-a = d-c ≠ 0` for points in a genuine Sidon set,
the *ordered* endpoint pairs coincide. -/
theorem nonzero_diff_unique {G : Type*} [AddCommGroup G]
    {A : Set G} (hA : IsSidon A) {a b c d : G}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a ≠ b) (heq : b - a = d - c) :
    a = c ∧ b = d := by
  have hsum : b + c = d + a := by
    calc
      b + c = (b - a) + (a + c) := by abel
      _ = (d - c) + (a + c) := by rw [heq]
      _ = d + a := by abel
  rcases hA b hb d hd c hc a ha hsum with h | h
  · exact ⟨h.2.symm, h.1⟩
  · exact False.elim (hab h.1.symm)

/-- Distinct directed edges of a Sidon set have distinct nonzero
differences: a pointwise, transport-friendly specialization. -/
theorem consecutive_diffs_injective {G : Type*} [AddCommGroup G]
    {A : Set G} (hA : IsSidon A)
    (a : ℕ → G) (ha : ∀ i, a i ∈ A)
    (hinj : Function.Injective a)
    {i j : ℕ}
    (heq : a (i + 1) - a i = a (j + 1) - a j) :
    i = j := by
  have hi_ne : a i ≠ a (i + 1) := by
    intro h
    have : i = i + 1 := hinj h
    omega
  have h := nonzero_diff_unique hA (ha i) (ha (i + 1))
    (ha j) (ha (j + 1)) hi_ne heq
  exact hinj h.1

#print axioms Erdos30.CyclicCut.nonzero_diff_unique
#print axioms Erdos30.CyclicCut.consecutive_diffs_injective

end Erdos30.CyclicCut
