import Mathlib

/-! A codegree-two interface for pairwise-compatible Sidon insertion batches.
This file proves the arithmetic collision bounds, not the hypergraph independence theorem. -/

namespace SidonBatch

def SumUnique (S : Set ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def PairwiseCompatible (A B : Set ℤ) : Prop :=
  ∀ p ∈ B, ∀ q ∈ B, SumUnique (A ∪ {p, q})

def Witness (A : Set ℤ) (x y z : ℤ) : Prop :=
  ∃ a ∈ A, x + y = a + z

/-- Fixing both positive slots leaves at most one negative slot. -/
theorem positive_pair_unique {A B : Set ℤ} (h : PairwiseCompatible A B)
    (hd : Disjoint A B) {p q s t : ℤ} (hs : s ∈ B) (ht : t ∈ B)
    (h₁ : Witness A p q s) (h₂ : Witness A p q t) : s = t := by
  obtain ⟨a, ha, h₁⟩ := h₁
  obtain ⟨b, hb, h₂⟩ := h₂
  have he : a + s = b + t := by omega
  rcases h s hs t ht a (by simp [ha]) s (by simp) b (by simp [hb]) t (by simp) he
    with hsame | hswap
  · exact hsame.2
  · exact False.elim ((Set.disjoint_left.mp hd ha) (hswap.1 ▸ ht))

/-- Fixing one positive slot and the negative slot fixes the other positive slot. -/
theorem mixed_pair_unique {A B : Set ℤ} (h : PairwiseCompatible A B)
    (hd : Disjoint A B) {p q s t : ℤ} (hs : s ∈ B) (ht : t ∈ B)
    (h₁ : Witness A p s q) (h₂ : Witness A p t q) : s = t := by
  obtain ⟨a, ha, h₁⟩ := h₁
  obtain ⟨b, hb, h₂⟩ := h₂
  have he : a + t = b + s := by omega
  rcases h s hs t ht a (by simp [ha]) t (by simp) b (by simp [hb]) s (by simp) he
    with hsame | hswap
  · exact hsame.2.symm
  · exact False.elim ((Set.disjoint_left.mp hd ha) (hswap.1 ▸ hs))

/-- The two orientations of a mixed pair cannot both occur. -/
theorem mixed_pair_no_reverse {A B : Set ℤ} (h : PairwiseCompatible A B)
    (hd : Disjoint A B) {p q s t : ℤ} (hs : s ∈ B) (ht : t ∈ B)
    (h₁ : Witness A p s q) (h₂ : Witness A q t p) : False := by
  obtain ⟨a, ha, h₁⟩ := h₁
  obtain ⟨b, hb, h₂⟩ := h₂
  have he : a + b = s + t := by omega
  rcases h s hs t ht a (by simp [ha]) b (by simp [hb]) s (by simp) t (by simp) he
    with hsame | hswap
  · exact (Set.disjoint_left.mp hd ha) (hsame.1 ▸ hs)
  · exact (Set.disjoint_left.mp hd ha) (hswap.1 ▸ ht)

/-- A pair of newcomers belongs to at most two distinct collision triples. -/
theorem collision_codegree_le_two {A : Set ℤ} {B : Finset ℤ}
    (h : PairwiseCompatible A (B : Set ℤ)) (hd : Disjoint A (B : Set ℤ))
    (p q : ℤ) :
    ∃ C : Finset ℤ, C.card ≤ 2 ∧ ∀ s ∈ B,
      (Witness A p q s ∨ Witness A p s q ∨ Witness A q s p) ↔ s ∈ C := by
  classical
  let P := B.filter fun s => Witness A p q s
  let M := B.filter fun s => Witness A p s q ∨ Witness A q s p
  have hP : P.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s hs t ht
    obtain ⟨hs, hsW⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht, htW⟩ := Finset.mem_filter.mp ht
    exact positive_pair_unique h hd hs ht hsW htW
  have hM : M.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro s hs t ht
    obtain ⟨hs, hsW⟩ := Finset.mem_filter.mp hs
    obtain ⟨ht, htW⟩ := Finset.mem_filter.mp ht
    rcases hsW with hsW | hsW <;> rcases htW with htW | htW
    · exact mixed_pair_unique h hd hs ht hsW htW
    · exact False.elim (mixed_pair_no_reverse h hd hs ht hsW htW)
    · exact False.elim (mixed_pair_no_reverse h hd ht hs htW hsW)
    · exact mixed_pair_unique h hd hs ht hsW htW
  refine ⟨P ∪ M, (Finset.card_union_le P M).trans ?_, ?_⟩
  · omega
  · intro s hs
    simp [P, M, hs]

end SidonBatch

#print axioms SidonBatch.positive_pair_unique
#print axioms SidonBatch.mixed_pair_unique
#print axioms SidonBatch.mixed_pair_no_reverse
#print axioms SidonBatch.collision_codegree_le_two
