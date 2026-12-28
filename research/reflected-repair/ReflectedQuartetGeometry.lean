import ReflectedRepair

open Finset

namespace ReflectedRepair

/-- The actual integer marks indexed by a subset of the quartet. -/
def marks (u : Fin 4 → ℤ) (S : Finset (Fin 4)) : Set ℤ :=
  u '' (↑S : Set (Fin 4))

private theorem marks_subset (u : Fin 4 → ℤ) (S : Finset (Fin 4)) :
    marks u S ⊆ Set.range u := by
  rintro x ⟨i, _, rfl⟩
  exact ⟨i, rfl⟩

private theorem mem_marks_iff {u : Fin 4 → ℤ} (hu : Function.Injective u)
    {S : Finset (Fin 4)} {i : Fin 4} : u i ∈ marks u S ↔ i ∈ S := by
  constructor
  · rintro ⟨j, hj, hji⟩
    exact hu hji ▸ hj
  · intro hi
    exact ⟨i, hi, rfl⟩

/-- The complement of a pair of distinct quartet indices is another pair.
The corresponding two old marks have exactly the sum of the two mirrors. -/
private theorem complement_sum (u : Fin 4 → ℤ) (t : ℤ)
    (ht : ∑ i, u i = 2*t) (i k : Fin 4) (hik : i ≠ k) :
    ∃ p q : Fin 4, p ≠ q ∧ (univ \ {i,k} : Finset (Fin 4)) = {p,q} ∧
      (t-u i)+(t-u k)=u p+u q := by
  have hc : (univ \ {i,k} : Finset (Fin 4)).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp [hik]
  obtain ⟨p,q,hpq,he⟩ := Finset.card_eq_two.mp hc
  have hs := Finset.sum_sdiff (f := u) (Finset.subset_univ ({i,k} : Finset (Fin 4)))
  rw [he, Finset.sum_pair hpq, Finset.sum_pair hik, ht] at hs
  exact ⟨p,q,hpq,he,by omega⟩

/-- The exact finite quartet constraints are equivalent to Sidon feasibility
of the actual reflected integer marks, under the single-reflection safety
and disjointness hypotheses. -/
theorem geometric_quartet_iff (u : Fin 4 → ℤ) (t : ℤ)
    (hu : Function.Injective u) (ht : ∑ i, u i = 2*t)
    (hA : Sidon (Set.range u))
    (hsafe : ∀ i ∈ Set.range u, Sidon (insert (t-i) (Set.range u)))
    (hdisj : ∀ i ∈ Set.range u, t-i ∉ Set.range u)
    (I J : Finset (Fin 4)) :
    Sidon (repaired t (marks u I) (marks u J)) ↔ Feasible I J := by
  rw [repair_iff t hA (marks_subset u I) (marks_subset u J) hsafe hdisj]
  constructor
  · rintro ⟨hcap,hcross⟩
    refine ⟨Finset.card_le_one.mpr ?_, ?_⟩
    · intro i hi k hk
      have hi' := Finset.mem_inter.mp hi
      have hk' := Finset.mem_inter.mp hk
      exact hu (hcap (u i) ((mem_marks_iff hu).mpr hi'.1)
        ((mem_marks_iff hu).mpr hi'.2) (u k) ((mem_marks_iff hu).mpr hk'.1)
        ((mem_marks_iff hu).mpr hk'.2))
    · intro K hc hKI hKJ
      obtain ⟨i,k,hik,rfl⟩ := Finset.card_eq_two.mp hc
      obtain ⟨p,q,_,he,hs⟩ := complement_sum u t ht i k hik
      have hi : i ∈ I := hKI (by simp)
      have hk : k ∈ I := hKI (by simp)
      have hp : p ∈ J := hKJ (by rw [he]; simp)
      have hq : q ∈ J := hKJ (by rw [he]; simp)
      exact hcross (u i) ((mem_marks_iff hu).mpr hi) (u k) ((mem_marks_iff hu).mpr hk)
        (u p) ((mem_marks_iff hu).mpr hp) (u q) ((mem_marks_iff hu).mpr hq) hs
  · intro hf
    constructor
    · rintro x ⟨i,hi,rfl⟩ hxJ y ⟨k,hk,rfl⟩ hyJ
      have he := Finset.card_le_one.mp hf.1 i
        (Finset.mem_inter.mpr ⟨hi,(mem_marks_iff hu).mp hxJ⟩) k
        (Finset.mem_inter.mpr ⟨hk,(mem_marks_iff hu).mp hyJ⟩)
      exact congrArg u he
    · rintro x ⟨i,hi,rfl⟩ y ⟨k,hk,rfl⟩ a ⟨p,hp,rfl⟩ b ⟨q,hq,rfl⟩ hs
      by_cases hik : i = k
      · subst k
        have h := hsafe (u i) ⟨i,rfl⟩
          (Set.mem_insert_iff.mpr (Or.inl rfl))
          (Set.mem_insert_iff.mpr (Or.inl rfl))
          (Set.mem_insert_iff.mpr (Or.inr ⟨p,rfl⟩))
          (Set.mem_insert_iff.mpr (Or.inr ⟨q,rfl⟩)) hs
        rcases h with he | he
        · have hm : u p ∈ Set.range u := ⟨p,rfl⟩
          exact hdisj (u i) ⟨i,rfl⟩ (he.1.symm ▸ hm)
        · have hm : u q ∈ Set.range u := ⟨q,rfl⟩
          exact hdisj (u i) ⟨i,rfl⟩ (he.1.symm ▸ hm)
      · obtain ⟨r,s,_,he,hs'⟩ := complement_sum u t ht i k hik
        have hm := hA (show u r ∈ Set.range u from ⟨r,rfl⟩)
          (show u s ∈ Set.range u from ⟨s,rfl⟩)
          (show u p ∈ Set.range u from ⟨p,rfl⟩)
          (show u q ∈ Set.range u from ⟨q,rfl⟩) (hs'.symm.trans hs)
        have hsub : (univ \ {i,k} : Finset (Fin 4)) ⊆ J := by
          rw [he]
          rcases hm with h | h
          · have hr := hu h.1
            have hs₂ := hu h.2
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · rwa [hr]
            · rwa [hs₂]
          · have hr := hu h.1
            have hs₂ := hu h.2
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · rwa [hr]
            · rwa [hs₂]
        exact hf.2 {i,k} (by simp [hik])
          (by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hi
            · exact hk) hsub

/-- The abstract quartet budget is attained on the original integer marks. -/
theorem geometric_quartet_budget (u : Fin 4 → ℤ) (t : ℤ)
    (hu : Function.Injective u) (ht : ∑ i, u i = 2*t)
    (hA : Sidon (Set.range u))
    (hsafe : ∀ i ∈ Set.range u, Sidon (insert (t-i) (Set.range u)))
    (hdisj : ∀ i ∈ Set.range u, t-i ∉ Set.range u) (I : Finset (Fin 4)) :
    (∀ J, Sidon (repaired t (marks u I) (marks u J)) → J.card ≤ cap I.card) ∧
      ∃ J, Sidon (repaired t (marks u I) (marks u J)) ∧ J.card = cap I.card := by
  obtain ⟨hupper,J,hJ,hsize⟩ := quartet_exact_budget I
  exact ⟨fun J h => hupper J ((geometric_quartet_iff u t hu ht hA hsafe hdisj I J).mp h),
    J,(geometric_quartet_iff u t hu ht hA hsafe hdisj I J).mpr hJ,hsize⟩

end ReflectedRepair

#print axioms ReflectedRepair.geometric_quartet_iff
#print axioms ReflectedRepair.geometric_quartet_budget
