import ReflectedRepair

open Finset
namespace ReflectedRepair

noncomputable section

/-- A pair of reflected indices has an old-pair sum collision. -/
def Collision (t : ℤ) (A K : Finset ℤ) : Prop :=
  ∃ p ∈ A, ∃ q ∈ A, 2*t - (∑ i ∈ K,i) = p+q

noncomputable def victim (t default : ℤ) (A K : Finset ℤ) : ℤ := by
  classical
  exact if h : Collision t A K then Classical.choose h else default

theorem victim_mem {t default : ℤ} {A K : Finset ℤ} (hd : default ∈ A) :
    victim t default A K ∈ A := by
  classical
  unfold victim
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact hd

/-- One chosen deletion kills every representation of a colliding pair sum. -/
theorem victim_hits {t default p q : ℤ} {A K : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hp : p ∈ A) (hq : q ∈ A)
    (he : 2*t - (∑ i ∈ K,i) = p+q) :
    victim t default A K = p ∨ victim t default A K = q := by
  classical
  have h : Collision t A K := ⟨p,hp,q,hq,he⟩
  rw [victim,dite_eq_left h]
  obtain ⟨ha,b,hb,hab⟩ := Classical.choose_spec h
  have hmatch := hA ha hb hp hq (hab.symm.trans he)
  rcases hmatch with ⟨h₁,_⟩ | ⟨h₁,_⟩
  · exact Or.inl h₁
  · exact Or.inr h₁

/-- Every nonempty collection of k individually safe reflected points can be
inserted simultaneously with at most k-1+choose(k,2) old deletions.
The global sharp lower construction is a separate theorem. -/
theorem universal_upper (t : ℤ) {A I : Finset ℤ} (hI : I ⊆ A)
    (hne : I.Nonempty) (hA : Sidon (↑A : Set ℤ))
    (hsafe : ∀ i ∈ (↑A : Set ℤ), Sidon (insert (t-i) (↑A : Set ℤ)))
    (hdisj : ∀ i ∈ (↑A : Set ℤ), t-i ∉ (↑A : Set ℤ)) :
    ∃ D : Finset ℤ, D ⊆ A ∧ D.card ≤ I.card-1+I.card.choose 2 ∧
      Sidon (repaired t (↑I : Set ℤ) (↑(A \ D) : Set ℤ)) := by
  classical
  obtain ⟨keep,hkeep⟩ := hne
  let D := I.erase keep ∪ (I.powersetCard 2).image (victim t keep A)
  refine ⟨D, ?_, ?_, ?_⟩
  · intro a ha
    rcases Finset.mem_union.mp ha with h | h
    · exact hI (Finset.mem_erase.mp h).2
    · obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp h
      exact victim_mem (hI hkeep)
  · have h1 := Finset.card_union_le (I.erase keep) ((I.powersetCard 2).image (victim t keep A))
    have h2 := Finset.card_image_le (s := I.powersetCard 2) (f := victim t keep A)
    rw [Finset.card_erase_of_mem hkeep] at h1
    rw [Finset.card_powersetCard] at h2
    exact h1.trans (Nat.add_le_add_left h2 _)
  · have hIs : (↑I : Set ℤ) ⊆ (↑A : Set ℤ) := hI
    have hJs : (↑(A \ D) : Set ℤ) ⊆ (↑A : Set ℤ) :=
      fun _ h => (Finset.mem_sdiff.mp h).1
    apply (repair_iff t hA hIs hJs hsafe hdisj).2
    constructor
    · intro i hi hj j hjI hjJ
      have heq {a : ℤ} (ha : a ∈ I) (hJ : a ∈ A \ D) : a = keep := by
        by_contra h
        have hdel : a ∈ D := Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h,ha⟩)
        exact (Finset.mem_sdiff.mp hJ).2 hdel
      exact (heq hi hj).trans (heq hjI hjJ).symm
    · intro i hi k hk p hp q hq he
      have hpA := (Finset.mem_sdiff.mp hp).1
      have hqA := (Finset.mem_sdiff.mp hq).1
      by_cases hik : i = k
      · subst k
        have hm := hsafe i (hI hi)
          (Set.mem_insert_iff.mpr (Or.inl rfl))
          (Set.mem_insert_iff.mpr (Or.inl rfl))
          (Set.mem_insert_iff.mpr (Or.inr hpA))
          (Set.mem_insert_iff.mpr (Or.inr hqA)) he
        rcases hm with ⟨h₁,_⟩ | ⟨h₁,_⟩
        · exact hdisj i (hI hi) (by rw [h₁]; exact hpA)
        · exact hdisj i (hI hi) (by rw [h₁]; exact hqA)
      · let K : Finset ℤ := {i,k}
        have hK : K ∈ I.powersetCard 2 := by
          refine Finset.mem_powersetCard.mpr ⟨?_,?_⟩
          · intro z hz
            have hz' : z = i ∨ z = k := by simpa [K] using hz
            rcases hz' with rfl | rfl
            · exact hi
            · exact hk
          · exact Finset.card_pair hik
        have hsum : ∑ z ∈ K,z = i+k := by simp [K,hik]
        have he' : 2*t - (∑ z ∈ K,z) = p+q := by rw [hsum]; omega
        have hit := victim_hits (default := keep) hA hpA hqA he'
        have hmem : victim t keep A K ∈ D :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ hK)
        rcases hit with h | h
        · exact (Finset.mem_sdiff.mp hp).2 (h ▸ hmem)
        · exact (Finset.mem_sdiff.mp hq).2 (h ▸ hmem)
end
end ReflectedRepair
#print axioms ReflectedRepair.universal_upper
