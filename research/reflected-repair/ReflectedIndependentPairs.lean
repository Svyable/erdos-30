import ReflectedRepairGeneral

open Finset

namespace ReflectedRepair

noncomputable section

/-- Independent pair obstructions give a matching universal lower tariff.
Every selected index pair has its own old-old collision, disjoint from the
inserted indices and from every other such collision pair. -/
theorem independent_pair_lower (t : ℤ) {A I D : Finset ℤ}
    (hI : I ⊆ A) (hA : Sidon (↑A : Set ℤ))
    (hsafe : ∀ i ∈ (↑A : Set ℤ), Sidon (insert (t-i) (↑A : Set ℤ)))
    (hdisj : ∀ i ∈ (↑A : Set ℤ), t-i ∉ (↑A : Set ℤ))
    (aux : Finset ℤ → Finset ℤ)
    (hpair : ∀ K ∈ I.powersetCard 2, (aux K).card = 2 ∧ aux K ⊆ A ∧
      Disjoint I (aux K) ∧ (∑ z ∈ aux K,z) = 2*t-(∑ z ∈ K,z))
    (hsep : ∀ K ∈ I.powersetCard 2, ∀ L ∈ I.powersetCard 2, K ≠ L →
      Disjoint (aux K) (aux L))
    (hrepair : Sidon (repaired t (↑I : Set ℤ) (↑(A \ D) : Set ℤ))) :
    I.card-1+I.card.choose 2 ≤ D.card := by
  classical
  have hIs : (↑I : Set ℤ) ⊆ (↑A : Set ℤ) := hI
  have hJs : (↑(A \ D) : Set ℤ) ⊆ (↑A : Set ℤ) :=
    fun _ h => (Finset.mem_sdiff.mp h).1
  obtain ⟨hcap,hcross⟩ := (repair_iff t hA hIs hJs hsafe hdisj).mp hrepair
  have hkeep : (I \ D).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact hcap i (Finset.mem_sdiff.mp hi).1
      (Finset.mem_sdiff.mpr ⟨hI (Finset.mem_sdiff.mp hi).1,(Finset.mem_sdiff.mp hi).2⟩)
      j (Finset.mem_sdiff.mp hj).1
      (Finset.mem_sdiff.mpr ⟨hI (Finset.mem_sdiff.mp hj).1,(Finset.mem_sdiff.mp hj).2⟩)
  have hcount := Finset.card_sdiff_add_card_inter I D
  let P := I.powersetCard 2
  have hit : ∀ K ∈ P, ∃ x, x ∈ aux K ∧ x ∈ D := by
    intro K hK
    by_contra! hnone
    obtain ⟨hc,hsub,_,hs⟩ := hpair K hK
    obtain ⟨p,q,hpq,hpqset⟩ := Finset.card_eq_two.mp hc
    obtain ⟨i,k,hik,hikset⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hK).2
    have hiK : i ∈ K := by rw [hikset]; simp
    have hkK : k ∈ K := by rw [hikset]; simp
    have hpK : p ∈ aux K := by rw [hpqset]; simp
    have hqK : q ∈ aux K := by rw [hpqset]; simp
    have hi := (Finset.mem_powersetCard.mp hK).1 hiK
    have hk := (Finset.mem_powersetCard.mp hK).1 hkK
    have hp : p ∈ A \ D := Finset.mem_sdiff.mpr ⟨hsub hpK,hnone p hpK⟩
    have hq : q ∈ A \ D := Finset.mem_sdiff.mpr ⟨hsub hqK,hnone q hqK⟩
    rw [hpqset, hikset, Finset.sum_pair hpq, Finset.sum_pair hik] at hs
    exact hcross i hi k hk p hp q hq (by omega)
  let pick (K : Finset ℤ) : ℤ :=
    if h : K ∈ P then Classical.choose (hit K h) else 0
  have hpick : ∀ K ∈ P, pick K ∈ aux K ∧ pick K ∈ D := by
    intro K hK
    dsimp only [pick]
    rw [dite_eq_left hK]
    exact Classical.choose_spec (hit K hK)
  let V := P.image pick
  have hVD : V ⊆ D := by
    intro x hx
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hx
    exact (hpick K hK).2
  have hVcard : V.card = I.card.choose 2 := by
    change (P.image pick).card = _
    rw [Finset.card_image_iff.mpr ?_]
    · exact Finset.card_powersetCard _ _
    · intro K hK L hL he
      by_contra hne
      exact Finset.disjoint_left.mp (hsep K hK L hL hne) (hpick K hK).1
        (he.symm ▸ (hpick L hL).1)
  have hsep' : Disjoint (I ∩ D) V := by
    apply Finset.disjoint_left.mpr
    intro x hx hV
    obtain ⟨K,hK,rfl⟩ := Finset.mem_image.mp hV
    exact Finset.disjoint_left.mp (hpair K hK).2.2.1 (Finset.mem_inter.mp hx).1
      (hpick K hK).1
  have hsub : I ∩ D ∪ V ⊆ D := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_inter.mp h).2
    · exact hVD h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hsep',hVcard] at hc
  omega

/-- Matching exact attainment for every instance with independent pair
obstructions; no geometric representation of these obstructions assumed. -/
theorem independent_pair_exact (t : ℤ) {A I : Finset ℤ}
    (hI : I ⊆ A) (hne : I.Nonempty) (hA : Sidon (↑A : Set ℤ))
    (hsafe : ∀ i ∈ (↑A : Set ℤ), Sidon (insert (t-i) (↑A : Set ℤ)))
    (hdisj : ∀ i ∈ (↑A : Set ℤ), t-i ∉ (↑A : Set ℤ))
    (aux : Finset ℤ → Finset ℤ)
    (hpair : ∀ K ∈ I.powersetCard 2, (aux K).card = 2 ∧ aux K ⊆ A ∧
      Disjoint I (aux K) ∧ (∑ z ∈ aux K,z) = 2*t-(∑ z ∈ K,z))
    (hsep : ∀ K ∈ I.powersetCard 2, ∀ L ∈ I.powersetCard 2, K ≠ L →
      Disjoint (aux K) (aux L)) :
    ∃ D : Finset ℤ, D ⊆ A ∧ D.card = I.card-1+I.card.choose 2 ∧
      Sidon (repaired t (↑I : Set ℤ) (↑(A \ D) : Set ℤ)) := by
  obtain ⟨D,hD,hupper,hrepair⟩ := universal_upper t hI hne hA hsafe hdisj
  have hlower := independent_pair_lower t hI hA hsafe hdisj aux hpair hsep hrepair
  exact ⟨D,hD,Nat.le_antisymm hupper hlower,hrepair⟩

end
end ReflectedRepair

#print axioms ReflectedRepair.independent_pair_lower
#print axioms ReflectedRepair.independent_pair_exact
