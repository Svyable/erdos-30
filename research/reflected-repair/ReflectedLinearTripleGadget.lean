import ReflectedAllK

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- Nonzero coordinates consume at least one unit of integral L1 mass. -/
theorem card_le_integral_l1 {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (v : α→ℤ) (h : ∀ i∈S,v i≠0) :
    (S.card:ℤ)≤∑ i,|v i| := by
  calc
    _ = ∑ _i∈S,(1:ℤ) := by simp
    _ ≤ ∑ i∈S,|v i| := Finset.sum_le_sum (fun i hi=>by
      have hn := h i hi
      rcases lt_or_gt_of_ne hn with hn|hn
      · rw [abs_of_neg hn]; omega
      · rw [abs_of_pos hn]; omega)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>abs_nonneg _)

/-- A fixed positive triple has at least three minus the number of
negative triples untouched vertices. This is the mixed-sign obstruction. -/
theorem untouched_positive_triple {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q → (triple P∩triple Q).card≤1)
    (u : α→ℤ) (w : ι→ℤ)
    (hrel : ∀ i,u i=∑ P,if i∈triple P then w P else 0)
    (P : ι) (hP : 0<w P) :
    ∃ U : Finset α,(∀ i∈U,1≤u i) ∧
      3≤U.card+((univ : Finset ι).filter (fun Q=>w Q<0)).card := by
  classical
  let N := (univ : Finset ι).filter (fun Q=>w Q<0)
  let U := triple P\(N.biUnion triple)
  have hbound : (triple P∩N.biUnion triple).card≤N.card := by
    rw [Finset.inter_biUnion]
    calc
      _ ≤ ∑ Q∈N,(triple P∩triple Q).card := Finset.card_biUnion_le
      _ ≤ ∑ _Q∈N,1 := Finset.sum_le_sum (fun Q hQ=>hlin P Q (by
        intro h
        subst Q
        have hn := (Finset.mem_filter.mp hQ).2
        omega))
      _ = _ := by simp
  have hcard := Finset.card_sdiff_add_card_inter (triple P) (N.biUnion triple)
  rw [ht P] at hcard
  refine ⟨U,?_,?_⟩
  · intro i hi
    obtain ⟨hiP,hin⟩ := Finset.mem_sdiff.mp hi
    have hn (Q : ι) : 0≤(if i∈triple Q then w Q else 0) := by
      split_ifs with hiQ
      · by_contra hneg
        have hQN : Q∈N := by
          apply Finset.mem_filter.mpr
          exact ⟨Finset.mem_univ _,by omega⟩
        exact hin (Finset.mem_biUnion.mpr ⟨Q,hQN,hiQ⟩)
      · exact le_rfl
    have hl := Finset.single_le_sum (f:=fun Q=>if i∈triple Q then w Q else 0)
      (fun Q _=>hn Q) (Finset.mem_univ P)
    rw [ite_eq_left hiP] at hl
    rw [hrel]
    omega
  · change 3≤(triple P\N.biUnion triple).card+N.card
    omega

/-- A signed integral relation of weight at most four cannot involve
both positive and negative triple labels. -/
theorem linearTriple_no_mixed_sign {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q → (triple P∩triple Q).card≤1)
    (u : α→ℤ) (w : ι→ℤ)
    (hrel : ∀ i,u i=∑ P,if i∈triple P then w P else 0)
    (hL : (∑ i,|u i|)+(∑ P,|w P|)≤4) :
    (∀ P,0≤w P) ∨ (∀ P,w P≤0) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨⟨Q,hQ⟩,⟨P,hP⟩⟩ := h
  let N := (univ : Finset ι).filter (fun Q=>w Q<0)
  let S := (univ : Finset ι).filter (fun Q=>0<w Q)
  obtain ⟨U,hU,hUc⟩ := untouched_positive_triple triple ht hlin u w hrel P hP
  have hrel' (i : α) : -u i=∑ P,if i∈triple P then -w P else 0 := by
    rw [hrel,←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro Q _
    split_ifs <;> simp
  obtain ⟨V,hV,hVc⟩ := untouched_positive_triple triple ht hlin
    (fun i=> -u i) (fun P=> -w P) hrel' Q (by omega)
  change 3≤U.card+N.card at hUc
  have he : (univ : Finset ι).filter (fun Q=> -w Q<0)=S := by
    ext R
    simp [S]
  rw [he] at hVc
  have hUV : Disjoint U V := Finset.disjoint_left.mpr (fun i hi hu=>by
    have h1 := hU i hi
    have h2 := hV i hu
    omega)
  have hNS : Disjoint N S := Finset.disjoint_left.mpr (fun i hi hj=>by
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := (Finset.mem_filter.mp hj).2
    omega)
  have hUVc := card_le_integral_l1 (U∪V) u (fun i hi=>by
    rcases Finset.mem_union.mp hi with hi|hi
    · have := hU i hi; omega
    · have := hV i hi; omega)
  have hNSc := card_le_integral_l1 (N∪S) w (fun i hi=>by
    rcases Finset.mem_union.mp hi with hi|hi
    · have := (Finset.mem_filter.mp hi).2; omega
    · have := (Finset.mem_filter.mp hi).2; omega)
  rw [Finset.card_union_of_disjoint hUV] at hUVc
  rw [Finset.card_union_of_disjoint hNS] at hNSc
  omega

/-- Nonnegative short relations are exactly one prescribed quartet,
or the zero relation. -/
theorem linearTriple_nonneg_short {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (u : α→ℤ) (w : ι→ℤ) (hw : ∀ P,0≤w P)
    (hrel : ∀ i,u i=∑ P,if i∈triple P then w P else 0)
    (hL : (∑ i,|u i|)+(∑ P,|w P|)≤4) :
    ((∀ i,u i=0) ∧ (∀ P,w P=0)) ∨
    ∃ P,(∀ Q,w Q=if Q=P then 1 else 0) ∧
      (∀ i,u i=if i∈triple P then 1 else 0) := by
  classical
  have hu (i : α) : 0≤u i := by
    rw [hrel]
    exact Finset.sum_nonneg (fun P _=>by split_ifs <;> simp [hw])
  have hs : (∑ i,u i)=3*(∑ P,w P) := by
    calc
      _ = ∑ i,∑ P,if i∈triple P then w P else 0 :=
        Finset.sum_congr rfl (fun i _=>hrel i)
      _ = ∑ P,∑ i,if i∈triple P then w P else 0 := Finset.sum_comm
      _ = ∑ P,3*w P := by
        apply Finset.sum_congr rfl
        intro P _
        rw [←Finset.sum_filter]
        have he : (univ : Finset α).filter (fun i=>i∈triple P)=triple P := by ext i; simp
        rw [he]
        simp [ht]
      _ = _ := by rw [Finset.mul_sum]
  have hB : (∑ P,w P)≤1 := by
    simp only [abs_of_nonneg (hu _),abs_of_nonneg (hw _)] at hL
    omega
  by_cases hz : ∀ P,w P=0
  · left
    refine ⟨?_,hz⟩
    intro i
    simp [hrel,hz]
  · right
    push Not at hz
    obtain ⟨P,hP⟩ := hz
    have hp : w P=1 := by
      have h := Finset.single_le_sum (f:=w) (fun Q _=>hw Q) (Finset.mem_univ P)
      have := hw P
      omega
    let S := (univ : Finset ι).filter (fun Q=>w Q≠0)
    have hS := card_le_integral_l1 S w (fun Q hQ=>(Finset.mem_filter.mp hQ).2)
    simp only [abs_of_nonneg (hw _)] at hS
    have hSc : S.card≤1 := by omega
    have he (Q : ι) : w Q=if Q=P then 1 else 0 := by
      by_cases h : Q=P
      · subst Q
        simp [hp]
      · rw [ite_eq_right h]
        by_contra hQ
        have hQP : Q=P := Finset.card_le_one.mp hSc _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hQ⟩)
          _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hP⟩)
        exact h hQP
    refine ⟨P,he,?_⟩
    intro i
    rw [hrel]
    calc
      (∑ Q,if i∈triple Q then w Q else 0) = ∑ Q,if Q=P then (if i∈triple P then (1:ℤ) else 0) else 0 := by
        apply Finset.sum_congr rfl
        intro Q _
        rw [he]
        by_cases h : Q=P
        · subst Q
          simp
        · simp [h]
      _ = _ := by simp

/-- Full short relation classification, including signs. -/
theorem linearTriple_short_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q → (triple P∩triple Q).card≤1)
    (u : α→ℤ) (w : ι→ℤ)
    (hrel : ∀ i,u i=∑ P,if i∈triple P then w P else 0)
    (hL : (∑ i,|u i|)+(∑ P,|w P|)≤4) :
    ((∀ i,u i=0) ∧ (∀ P,w P=0)) ∨
    ∃ (P : ι) (σ : ℤ),(σ=1 ∨ σ= -1) ∧ (∀ Q,w Q=if Q=P then σ else 0) ∧
      (∀ i,u i=if i∈triple P then σ else 0) := by
  rcases linearTriple_no_mixed_sign triple ht hlin u w hrel hL with hw|hw
  · rcases linearTriple_nonneg_short triple ht u w hw hrel hL with hz|⟨P,hP,hU⟩
    · exact Or.inl hz
    · exact Or.inr ⟨P,1,Or.inl rfl,hP,hU⟩
  · have hrel' (i : α) : -u i=∑ P,if i∈triple P then -w P else 0 := by
      rw [hrel,←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro Q _
      split_ifs <;> simp
    have hL' : (∑ i,|-u i|)+(∑ P,|-w P|)≤4 := by simpa using hL
    rcases linearTriple_nonneg_short triple ht (fun i=> -u i) (fun P=> -w P)
      (fun P=>by have := hw P; omega) hrel' hL' with hz|⟨P,hP,hU⟩
    · left
      exact ⟨fun i=>by have h:=hz.1 i; omega,fun P=>by have h:=hz.2 P; omega⟩
    · right
      refine ⟨P,-1,Or.inr rfl,?_,?_⟩
      · intro Q
        have h := hP Q
        by_cases hh : Q=P <;> simp [hh] at h ⊢ <;> omega
      · intro i
        have h := hU i
        by_cases hh : i∈triple P <;> simp [hh] at h ⊢ <;> omega

end ReflectedRepair

#print axioms ReflectedRepair.card_le_integral_l1
#print axioms ReflectedRepair.untouched_positive_triple
#print axioms ReflectedRepair.linearTriple_no_mixed_sign
#print axioms ReflectedRepair.linearTriple_nonneg_short
#print axioms ReflectedRepair.linearTriple_short_relation
