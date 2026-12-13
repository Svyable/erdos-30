/-
# Empty-arc certificate in a finite additive group

If B occupies k slots and a test window I has L slots,
kL < |G| guarantees a translate of I missing B.
This is a deterministic union-bound lemma, not a random-model assertion.
-/
import Erdos30

namespace Erdos30.CyclicGap

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def forbiddenStarts (B I : Finset G) : Finset G :=
  (B.product I).image (fun x => x.1 - x.2)

theorem forbiddenStarts_card_le (B I : Finset G) :
    (forbiddenStarts B I).card ≤ B.card * I.card := by
  unfold forbiddenStarts
  exact (Finset.card_image_le).trans (by simp)

theorem exists_empty_translate [Fintype G] (B I : Finset G)
    (hbudget : B.card * I.card < Fintype.card G) :
    ∃ t : G, ∀ b ∈ B, ∀ i ∈ I, b ≠ t + i := by
  classical
  have hcard := forbiddenStarts_card_le B I
  have hnot : forbiddenStarts B I ≠ Finset.univ := by
    intro heq
    rw [heq, Finset.card_univ] at hcard
    exact (not_lt_of_ge hcard) hbudget
  have hex : ∃ t : G, t ∉ forbiddenStarts B I := by
    by_contra hn
    apply hnot
    apply Finset.eq_univ_iff_forall.mpr
    intro t
    by_contra ht
    exact hn ⟨t, ht⟩
  obtain ⟨t, ht⟩ := hex
  refine ⟨t, ?_⟩
  intro b hb i hi heq
  apply ht
  apply Finset.mem_image.mpr
  refine ⟨(b, i), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨hb, hi⟩
  · dsimp
    calc
      b - i = (t + i) - i := congrArg (fun x => x - i) heq
      _ = t := by simp

#print axioms Erdos30.CyclicGap.forbiddenStarts_card_le
#print axioms Erdos30.CyclicGap.exists_empty_translate
end Erdos30.CyclicGap
