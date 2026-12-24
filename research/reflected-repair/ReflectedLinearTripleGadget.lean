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


namespace ReflectedRepair

/-- The selected marks are independent lattice units, and each outside
mark is the negative sum of the three units in its triple. -/
def tripleCoord {α ι : Type*} [DecidableEq α] (triple : ι→Finset α)
    (a : α⊕ι) (i : α) : ℤ :=
  match a with
  | .inl j => if j=i then 1 else 0
  | .inr P => if i∈triple P then -1 else 0

theorem tripleCoord_abs_le_one {α ι : Type*} [DecidableEq α]
    (triple : ι→Finset α) (a : α⊕ι) (i : α) :
    |tripleCoord triple a i|≤1 := by
  rcases a with a|a <;> simp only [tripleCoord] <;> split_ifs <;> norm_num

noncomputable def tripleEncode {α ι : Type*} [Fintype α] [DecidableEq α]
    (triple : ι→Finset α) (a : α⊕ι) : ℤ :=
  radix (fun j=>tripleCoord triple a ((Fintype.equivFin α).symm j))

theorem tripleEncode_four_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (a b c d : α⊕ι) (sa sb sc sd : ℤ)
    (ha : |sa|≤1) (hb : |sb|≤1) (hc : |sc|≤1) (hd : |sd|≤1)
    (he : sa*tripleEncode triple a+sb*tripleEncode triple b+
      sc*tripleEncode triple c+sd*tripleEncode triple d=0) :
    ∀ i,(∑ z,fourWeight a b c d sa sb sc sd z * tripleCoord triple z i)=0 := by
  classical
  have H := radix_four_relation
    (fun j=>tripleCoord triple a ((Fintype.equivFin α).symm j))
    (fun j=>tripleCoord triple b ((Fintype.equivFin α).symm j))
    (fun j=>tripleCoord triple c ((Fintype.equivFin α).symm j))
    (fun j=>tripleCoord triple d ((Fintype.equivFin α).symm j))
    (fun j=>tripleCoord_abs_le_one triple a _) (fun j=>tripleCoord_abs_le_one triple b _)
    (fun j=>tripleCoord_abs_le_one triple c _) (fun j=>tripleCoord_abs_le_one triple d _)
    sa sb sc sd ha hb hc hd he
  intro i
  have h := H (Fintype.equivFin α i)
  simp at h
  simpa [fourWeight,pointWeight,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,
    Finset.sum_ite_eq',mul_assoc] using h

theorem tripleCoord_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (w : α⊕ι→ℤ) (h : ∀ i,(∑ z,w z*tripleCoord triple z i)=0) :
    ∀ i,w (.inl i)=∑ P,if i∈triple P then w (.inr P) else 0 := by
  classical
  intro i
  have hi:=h i
  rw [Fintype.sum_sum_type] at hi
  have h1 : (∑ j : α,w (.inl j)*tripleCoord triple (.inl j) i)=w (.inl i) := by
    simp [tripleCoord,mul_ite]
  have h2 : (∑ P : ι,w (.inr P)*tripleCoord triple (.inr P) i)=
      -(∑ P,if i∈triple P then w (.inr P) else 0) := by
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro P _
    by_cases hp : i∈triple P <;> simp [tripleCoord,hp]
  rw [h1,h2] at hi
  omega

/-- All signed relations of integral L1 weight at most four in the
actual lattice are either zero or one complete triple plus its outside
mark, all with the same sign. -/
theorem tripleCoord_short_classify {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (w : α⊕ι→ℤ) (h : ∀ i,(∑ z,w z*tripleCoord triple z i)=0)
    (hL : (∑ z,|w z|)≤4) :
    (∀ z,w z=0) ∨
      ∃ (P : ι) (σ : ℤ),(σ=1 ∨ σ= -1) ∧
        (∀ Q,w (.inr Q)=if Q=P then σ else 0) ∧
        (∀ i,w (.inl i)=if i∈triple P then σ else 0) := by
  rw [Fintype.sum_sum_type] at hL
  rcases linearTriple_short_relation triple ht hlin (fun i=>w (.inl i))
    (fun P=>w (.inr P)) (tripleCoord_relation triple w h) hL with hz|hx
  · left
    rintro (i|P)
    · exact hz.1 i
    · exact hz.2 P
  · exact Or.inr hx

theorem tripleCoord_short_charge {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (w : α⊕ι→ℤ) (h : ∀ i,(∑ z,w z*tripleCoord triple z i)=0)
    (hL : (∑ z,|w z|)≤4) :
    (∑ z,w z)=0 ∨ (∑ z,w z)=4 ∨ (∑ z,w z)= -4 := by
  classical
  rcases tripleCoord_short_classify triple ht hlin w h hL with hz|⟨P,σ,hσ,hP,hU⟩
  · left
    simp [hz]
  · rw [Fintype.sum_sum_type]
    have h1 : (∑ i : α,w (.inl i))=3*σ := by
      simp only [hU]
      rw [←Finset.sum_filter]
      have hf : univ.filter (fun i=>i∈triple P)=triple P := by ext i; simp
      rw [hf,Finset.sum_const,nsmul_eq_mul,ht]
      norm_num
    have h2 : (∑ Q : ι,w (.inr Q))=σ := by simp [hP]
    rw [h1,h2]
    rcases hσ with rfl|rfl <;> norm_num

end ReflectedRepair

#print axioms ReflectedRepair.tripleCoord_abs_le_one
#print axioms ReflectedRepair.tripleEncode_four_relation
#print axioms ReflectedRepair.tripleCoord_relation
#print axioms ReflectedRepair.tripleCoord_short_classify
#print axioms ReflectedRepair.tripleCoord_short_charge


namespace ReflectedRepair

theorem tripleCoord_zero_weight {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (w : α⊕ι→ℤ) (h : ∀ i,(∑ z,w z*tripleCoord triple z i)=0)
    (hz : (∑ z,w z)=0) (hL : (∑ z,|w z|)≤4) :
    ∀ z,w z=0 := by
  classical
  rcases tripleCoord_short_classify triple ht hlin w h hL with h0|⟨P,σ,hσ,hP,hU⟩
  · exact h0
  · exfalso
    rw [Fintype.sum_sum_type] at hz
    have h1 : (∑ i : α,w (.inl i))=3*σ := by
      simp only [hU]
      rw [←Finset.sum_filter]
      have hf : univ.filter (fun i=>i∈triple P)=triple P := by ext i; simp
      rw [hf,Finset.sum_const,nsmul_eq_mul,ht]
      norm_num
    have h2 : (∑ Q : ι,w (.inr Q))=σ := by simp [hP]
    rw [h1,h2] at hz
    rcases hσ with rfl|rfl <;> omega

theorem tripleCoord_weight_le_one {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (w : α⊕ι→ℤ) (h : ∀ i,(∑ z,w z*tripleCoord triple z i)=0)
    (hL : (∑ z,|w z|)≤4) : ∀ z,w z≤1 := by
  rcases tripleCoord_short_classify triple ht hlin w h hL with h0|⟨P,σ,hσ,hP,hU⟩
  · intro z
    rw [h0]
    norm_num
  · rintro (i|Q)
    · rw [hU]
      split_ifs <;> omega
    · rw [hP]
      split_ifs <;> omega

theorem tripleEncode_charge_ne_two {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) (a b c d : (α⊕ι)) (sa sb sc sd : ℤ)
    (ha : |sa|≤1) (hb : |sb|≤1) (hc : |sc|≤1) (hd : |sd|≤1)
    (hcharge : sa+sb+sc+sd=2) :
    sa*tripleEncode triple a+sb*tripleEncode triple b+
      sc*tripleEncode triple c+sd*tripleEncode triple d≠0 := by
  intro he
  have hv := tripleEncode_four_relation triple a b c d sa sb sc sd ha hb hc hd he
  have hs : (∑ z,|fourWeight a b c d sa sb sc sd z|)≤4 := by
    have hh:=fourWeight_abs_sum_le a b c d sa sb sc sd
    omega
  have h := tripleCoord_short_charge triple ht hlin _ hv hs
  rw [fourWeight_sum,hcharge] at h
  omega

theorem tripleEncode_injective {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) :
    Function.Injective (tripleEncode triple) := by
  intro a b he
  have hv := tripleEncode_four_relation triple a b a a 1 (-1) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])
  have hs : (∑ z,|fourWeight a b a a 1 (-1) 0 0 z|)≤4 :=
    (fourWeight_abs_sum_le a b a a 1 (-1) 0 0).trans (by norm_num)
  have hw := tripleCoord_zero_weight triple ht hlin _ hv (by rw [fourWeight_sum]; norm_num) hs
  by_contra hne
  have h := hw a
  simp [fourWeight,pointWeight,hne] at h

/-- Every old-old pair collision is trivial, even for repeated labels. -/
theorem tripleEncode_sidon {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) :
    Sidon (Set.range (tripleEncode triple)) := by
  rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩ he
  have hv := tripleEncode_four_relation triple a b c d 1 1 (-1) (-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hs : (∑ z,|fourWeight a b c d 1 1 (-1) (-1) z|)≤4 :=
    (fourWeight_abs_sum_le a b c d 1 1 (-1) (-1)).trans (by norm_num)
  have hw := tripleCoord_zero_weight triple ht hlin _ hv (by rw [fourWeight_sum]; norm_num) hs
  by_cases hac : a=c
  · subst c
    exact Or.inl ⟨rfl,by linarith⟩
  by_cases had : a=d
  · subst d
    exact Or.inr ⟨rfl,by linarith⟩
  have ha := hw a
  simp [fourWeight,pointWeight,hac,had] at ha
  split_ifs at ha <;> omega

/-- No old mark equals the negative of another old mark. -/
theorem tripleEncode_neg_disjoint {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) (a b : (α⊕ι)) :
    -tripleEncode triple a ≠ tripleEncode triple b := by
  intro he
  exact tripleEncode_charge_ne_two triple ht hlin a b a a 1 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-- A collision of two copies of the same reflected mark with an old
pair would give a nonnegative weight-four relation with a repeated mark. -/
theorem tripleEncode_no_double {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) (a b c : (α⊕ι)) :
    -tripleEncode triple a + -tripleEncode triple a ≠
      tripleEncode triple b+tripleEncode triple c := by
  intro he
  have hv := tripleEncode_four_relation triple a a b c 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hw := tripleCoord_weight_le_one triple ht hlin _ hv
    ((fourWeight_abs_sum_le a a b c 1 1 1 1).trans (by norm_num)) a
  simp only [fourWeight,pointWeight,one_mul] at hw
  split_ifs at hw <;> omega

theorem tripleEncode_single_safe {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι → Finset α)
    (ht : ∀ P, (triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (i : (α⊕ι)) :
    Sidon (insert (-tripleEncode triple i) (Set.range (tripleEncode triple))) := by
  have hA := tripleEncode_sidon triple ht hlin
  have hOne (p q r : (α⊕ι)) :
      -tripleEncode triple i+tripleEncode triple p ≠
        tripleEncode triple q+tripleEncode triple r := by
    intro h
    exact tripleEncode_charge_ne_two triple ht hlin i q r p 1 1 1 (-1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hd := tripleEncode_neg_disjoint triple ht hlin i
  have h₂ := tripleEncode_no_double triple ht hlin i
  intro a b c d ha hb hc heq h
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨a',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp hb with rfl | ⟨b',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨c',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp heq with rfl | ⟨d',rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact False.elim (hd d' (by linarith))
  · exact False.elim (hd c' (by linarith))
  · exact False.elim (h₂ c' d' h)
  · exact False.elim (hd b' (by linarith))
  · exact Or.inl ⟨rfl,by linarith⟩
  · exact Or.inr ⟨rfl,by linarith⟩
  · exact False.elim (hOne b' c' d' h)
  · exact False.elim (hd a' (by linarith))
  · exact Or.inr ⟨by linarith,rfl⟩
  · exact Or.inl ⟨by linarith,rfl⟩
  · exact False.elim (hOne a' c' d' (by linarith))
  · exact False.elim (h₂ a' b' h.symm)
  · exact False.elim (hOne d' a' b' h.symm)
  · exact False.elim (hOne c' a' b' (by linarith))
  · exact hA ⟨a',rfl⟩ ⟨b',rfl⟩ ⟨c',rfl⟩ ⟨d',rfl⟩ h


end ReflectedRepair

#print axioms ReflectedRepair.tripleCoord_zero_weight
#print axioms ReflectedRepair.tripleCoord_weight_le_one
#print axioms ReflectedRepair.tripleEncode_charge_ne_two
#print axioms ReflectedRepair.tripleEncode_injective
#print axioms ReflectedRepair.tripleEncode_sidon
#print axioms ReflectedRepair.tripleEncode_neg_disjoint
#print axioms ReflectedRepair.tripleEncode_no_double
#print axioms ReflectedRepair.tripleEncode_single_safe


namespace ReflectedRepair

theorem tripleEncode_zero_four_classify {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (a b c d : α⊕ι)
    (he : tripleEncode triple a+tripleEncode triple b+
      tripleEncode triple c+tripleEncode triple d=0) :
    ∃ P : ι,
      (∀ Q,fourWeight a b c d 1 1 1 1 (.inr Q)=if Q=P then 1 else 0) ∧
      (∀ i,fourWeight a b c d 1 1 1 1 (.inl i)=if i∈triple P then 1 else 0) := by
  classical
  let w := fourWeight a b c d 1 1 1 1
  have hv := tripleEncode_four_relation triple a b c d 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using he)
  have hL : (∑ z,|w z|)≤4 :=
    (fourWeight_abs_sum_le a b c d 1 1 1 1).trans (by norm_num)
  have hn (x) : 0≤w x := by
    simp only [w,fourWeight,pointWeight,one_mul]
    split_ifs <;> norm_num
  rcases tripleCoord_short_classify triple ht hlin w hv hL with hz|⟨P,σ,hσ,hP,hU⟩
  · have H := hz a
    simp only [w,fourWeight,pointWeight,one_mul] at H
    split_ifs at H <;> omega
  · have h := hn (Sum.inr P)
    rw [hP,ite_eq_left rfl] at h
    have heσ : σ=1 := by omega
    exact ⟨P,by simpa [w,heσ] using hP,by simpa [w,heσ] using hU⟩

theorem tripleEncode_quartet_sum {α ι : Type*} [Fintype α] [DecidableEq α]
    (triple : ι→Finset α) (P : ι) (a b c : α)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c) (ht : triple P={a,b,c}) :
    tripleEncode triple (.inl a)+tripleEncode triple (.inl b)+
      tripleEncode triple (.inl c)+tripleEncode triple (.inr P)=0 := by
  classical
  have hcoord (x : α) :
      tripleCoord triple (.inl a) x+tripleCoord triple (.inl b) x+
        tripleCoord triple (.inl c) x+tripleCoord triple (.inr P) x=0 := by
    simp only [tripleCoord,ht,Finset.mem_insert,Finset.mem_singleton]
    by_cases ha : x=a
    · subst x
      simp [hab,hac,eq_comm]
    · by_cases hb : x=b
      · subst x
        simp [hab,hbc,eq_comm]
      · by_cases hc : x=c
        · subst x
          simp [hac,hbc,eq_comm]
        · simp [ha,hb,hc,Ne.symm ha,Ne.symm hb,Ne.symm hc]
  unfold tripleEncode radix
  rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro x _
  rw [←add_mul,←add_mul,←add_mul,hcoord,zero_mul]

/-- The actual integer encoding realizes every linear triple family as
a safe reflected repair instance; a retained vertex excludes each
incident outside label. -/
theorem tripleGraph_repair_iff {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (J : Finset (α⊕ι)) :
    Sidon (repaired 0
      (Set.range (fun i : α=>tripleEncode triple (.inl i)))
      ((tripleEncode triple) '' (↑J : Set (α⊕ι)))) ↔
    (∀ i j : α,Sum.inl i∈J→Sum.inl j∈J→i=j) ∧
    (∀ P i,i∈triple P→Sum.inl i∈J→Sum.inr P∉J) := by
  classical
  let f := tripleEncode triple
  have hf : Function.Injective f := tripleEncode_injective triple ht hlin
  have hA : Sidon (Set.range f) := tripleEncode_sidon triple ht hlin
  have hI : Set.range (fun i : α=>f (.inl i))⊆Set.range f := by
    rintro x ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  have hJ : f '' (↑J : Set (α⊕ι))⊆Set.range f := by
    rintro x ⟨p,_,rfl⟩
    exact ⟨p,rfl⟩
  have hs : ∀ i∈Set.range f,Sidon (insert (0-i) (Set.range f)) := by
    rintro x ⟨p,rfl⟩
    simpa [f] using tripleEncode_single_safe triple ht hlin p
  have hd : ∀ i∈Set.range f,0-i∉Set.range f := by
    rintro x ⟨p,rfl⟩ ⟨q,hq⟩
    exact tripleEncode_neg_disjoint triple ht hlin p q (by simpa [f] using hq.symm)
  change Sidon (repaired 0 (Set.range (fun i : α=>f (.inl i))) (f '' (↑J : Set (α⊕ι)))) ↔ _
  rw [repair_iff 0 hA hI hJ hs hd]
  constructor
  · rintro ⟨hcap,hcross⟩
    constructor
    · intro i j hi hj
      have h := hcap (f (.inl i)) ⟨i,rfl⟩ ⟨.inl i,hi,rfl⟩
        (f (.inl j)) ⟨j,rfl⟩ ⟨.inl j,hj,rfl⟩
      exact Sum.inl.inj (hf h)
    · intro P i hi hiJ hPJ
      have hc : ((triple P).erase i).card=2 := by rw [Finset.card_erase_of_mem hi,ht]
      obtain ⟨a,b,hab,he⟩ := Finset.card_eq_two.mp hc
      have ha : a∈(triple P).erase i := by rw [he]; simp
      have hb : b∈(triple P).erase i := by rw [he]; simp
      have ht' : triple P={a,b,i} := by
        rw [←Finset.insert_erase hi,he]
        ext x
        simp [or_comm,or_left_comm]
      have h := tripleEncode_quartet_sum triple P a b i hab
        (Finset.mem_erase.mp ha).1 (Finset.mem_erase.mp hb).1 ht'
      exact hcross (f (.inl a)) ⟨a,rfl⟩ (f (.inl b)) ⟨b,rfl⟩
        (f (.inl i)) ⟨.inl i,hiJ,rfl⟩ (f (.inr P)) ⟨.inr P,hPJ,rfl⟩
        (by dsimp [f] at h ⊢; linarith)
  · rintro ⟨hcap,hno⟩
    constructor
    · rintro x ⟨a,rfl⟩ ⟨a',ha',haeq⟩ y ⟨b,rfl⟩ ⟨b',hb',hbeq⟩
      have ha : Sum.inl a∈J := (hf haeq) ▸ ha'
      have hb : Sum.inl b∈J := (hf hbeq) ▸ hb'
      exact congrArg (fun z : α=>f (.inl z)) (hcap a b ha hb)
    · rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ z ⟨c,hc,rfl⟩ w ⟨d,hd,rfl⟩ h
      have he : f (.inl a)+f (.inl b)+f c+f d=0 := by linarith
      obtain ⟨P,hP,hU⟩ := tripleEncode_zero_four_classify triple ht hlin (.inl a) (.inl b) c d he
      have hOut := hP P
      have houtcase : c=Sum.inr P ∨ d=Sum.inr P := by
        by_contra! hn
        simp [fourWeight,pointWeight,Ne.symm hn.1,Ne.symm hn.2] at hOut
      have haux (i : α) (hmem : Sum.inl i∈J)
          (hweight : fourWeight (.inl a) (.inl b) c d 1 1 1 1 (.inl i)≥1)
          (hpJ : Sum.inr P∈J) : False := by
        apply hno P i _ hmem hpJ
        have hi:=hU i
        rw [hi] at hweight
        split_ifs at hweight <;> omega
      rcases houtcase with rfl|rfl
      · rcases d with i|Q
        · apply haux i hd _ hc
          simp only [fourWeight,pointWeight,one_mul]
          split_ifs <;> omega
        · have hQ:=hP Q
          simp only [fourWeight,pointWeight,one_mul,Sum.inr.injEq,reduceCtorEq,ite_false] at hQ
          split_ifs at hQ <;> omega
      · rcases c with i|Q
        · apply haux i hc _ hd
          simp only [fourWeight,pointWeight,one_mul]
          split_ifs <;> omega
        · have hQ:=hP Q
          simp only [fourWeight,pointWeight,one_mul,Sum.inr.injEq,reduceCtorEq,ite_false] at hQ
          split_ifs at hQ <;> omega

end ReflectedRepair

#print axioms ReflectedRepair.tripleEncode_zero_four_classify
#print axioms ReflectedRepair.tripleEncode_quartet_sum
#print axioms ReflectedRepair.tripleGraph_repair_iff


namespace ReflectedRepair

theorem tripleGraph_deleted_count {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (J : Finset ((α⊕ι))) :
    (univ \ J).card =
      ((univ : Finset α).filter (fun i => Sum.inl i∉J)).card+
      ((univ : Finset (ι)).filter (fun p => Sum.inr p∉J)).card := by
  classical
  let V := (univ : Finset α).filter (fun i => Sum.inl i∉J)
  let P := (univ : Finset (ι)).filter (fun x => Sum.inr x∉J)
  have hV : Function.Injective (Sum.inl : α → (α⊕ι)) := fun _ _ h => Sum.inl.inj h
  have hP : Function.Injective (Sum.inr : ι → (α⊕ι)) := fun _ _ h => Sum.inr.inj h
  have hd : Disjoint (V.image Sum.inl) (P.image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hy
    cases h
  have he : V.image Sum.inl ∪ P.image Sum.inr=univ \ J := by
    ext x
    rcases x with a | b <;> simp [V,P]
  rw [←he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hV,
    Finset.card_image_of_injective _ hP]


def tripleDegree {α ι : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (triple : ι→Finset α) (i : α) : ℕ :=
  ((univ : Finset ι).filter (fun P=>i∈triple P)).card

/-- Any repair retaining a selected vertex must pay for every incident
outside mark, in addition to all other selected vertices. -/
theorem tripleGraph_survivor_lower {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (J : Finset (α⊕ι)) (i : α) (hi : Sum.inl i∈J)
    (hJ : Sidon (repaired 0 (Set.range (fun v : α=>tripleEncode triple (.inl v)))
      ((tripleEncode triple) '' (↑J : Set (α⊕ι))))) :
    Fintype.card α-1+tripleDegree triple i≤((univ\J).image (tripleEncode triple)).card := by
  classical
  obtain ⟨hcap,hno⟩ := (tripleGraph_repair_iff triple ht hlin J).mp hJ
  rw [Finset.card_image_of_injective _ (tripleEncode_injective triple ht hlin),
    tripleGraph_deleted_count]
  have he : ((univ : Finset α).filter (fun j=>Sum.inl j∉J))=univ.erase i := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_erase,and_true]
    constructor
    · intro hn hj
      subst j
      exact hn hi
    · intro hne hj
      exact hne (hcap j i hj hi)
  rw [he,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ]
  apply Nat.add_le_add_left
  unfold tripleDegree
  apply Finset.card_le_card
  intro P hP
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hno P i (Finset.mem_filter.mp hP).2 hi⟩

/-- Retaining a prescribed vertex and exactly the nonincident outside
marks attains its deletion lower bound. -/
theorem tripleGraph_survivor_attains {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (i : α) :
    ∃ J : Finset (α⊕ι),Sum.inl i∈J ∧
      Sidon (repaired 0 (Set.range (fun v : α=>tripleEncode triple (.inl v)))
        ((tripleEncode triple) '' (↑J : Set (α⊕ι)))) ∧
      ((univ\J).image (tripleEncode triple)).card=Fintype.card α-1+tripleDegree triple i := by
  classical
  let J : Finset (α⊕ι) := {Sum.inl i} ∪
    ((univ : Finset ι).filter (fun P=>i∉triple P)).image Sum.inr
  have hV (j : α) : Sum.inl j∈J ↔ j=i := by simp [J]
  have hP (P : ι) : Sum.inr P∈J ↔ i∉triple P := by simp [J]
  refine ⟨J,(hV i).mpr rfl,?_,?_⟩
  · apply (tripleGraph_repair_iff triple ht hlin J).mpr
    constructor
    · intro a b ha hb
      exact ((hV a).mp ha).trans ((hV b).mp hb).symm
    · intro P j hj hjJ hPJ
      have he:= (hV j).mp hjJ
      subst j
      exact (hP P).mp hPJ hj
  · rw [Finset.card_image_of_injective _ (tripleEncode_injective triple ht hlin),
      tripleGraph_deleted_count]
    have he : ((univ : Finset α).filter (fun j=>Sum.inl j∉J))=univ.erase i := by
      ext j
      simp [hV]
    have hE : ((univ : Finset ι).filter (fun P=>Sum.inr P∉J))=
        univ.filter (fun P=>i∈triple P) := by ext P; simp [hP]
    rw [he,hE,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,tripleDegree]

theorem tripleGraph_no_survivor_attains {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1) :
    ∃ J : Finset (α⊕ι),(∀ i,Sum.inl i∉J) ∧
      Sidon (repaired 0 (Set.range (fun v : α=>tripleEncode triple (.inl v)))
        ((tripleEncode triple) '' (↑J : Set (α⊕ι)))) ∧
      ((univ\J).image (tripleEncode triple)).card=Fintype.card α := by
  classical
  let J : Finset (α⊕ι) := (univ : Finset ι).image Sum.inr
  have hV (i : α) : Sum.inl i∉J := by simp [J]
  have hP (P : ι) : Sum.inr P∈J := by simp [J]
  refine ⟨J,hV,?_,?_⟩
  · exact (tripleGraph_repair_iff triple ht hlin J).mpr
      ⟨fun i _ hi _=>False.elim (hV i hi),fun _ i _ hi=>False.elim (hV i hi)⟩
  · rw [Finset.card_image_of_injective _ (tripleEncode_injective triple ht hlin),
      tripleGraph_deleted_count]
    simp [hV,hP]

end ReflectedRepair

#print axioms ReflectedRepair.tripleGraph_deleted_count
#print axioms ReflectedRepair.tripleGraph_survivor_lower
#print axioms ReflectedRepair.tripleGraph_survivor_attains
#print axioms ReflectedRepair.tripleGraph_no_survivor_attains


namespace ReflectedRepair

/-- The exact survivor decision threshold depends only on the minimum
degree of the linear triple family. -/
theorem tripleGraph_survivor_decision {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (d : ℕ) :
    (∃ (J : Finset (α⊕ι)) (i : α),Sum.inl i∈J ∧
      Sidon (repaired 0 (Set.range (fun v : α=>tripleEncode triple (.inl v)))
        ((tripleEncode triple) '' (↑J : Set (α⊕ι)))) ∧
      ((univ\J).image (tripleEncode triple)).card≤Fintype.card α-1+d) ↔
    ∃ i,tripleDegree triple i≤d := by
  constructor
  · rintro ⟨J,i,hi,hJ,hb⟩
    have h := tripleGraph_survivor_lower triple ht hlin J i hi hJ
    exact ⟨i,by omega⟩
  · rintro ⟨i,hi⟩
    obtain ⟨J,hmem,hJ,hb⟩ := tripleGraph_survivor_attains triple ht hlin i
    exact ⟨J,i,hmem,hJ,by omega⟩

theorem tripleGraph_optimum_lower {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (hdeg : ∀ i,1≤tripleDegree triple i)
    (J : Finset (α⊕ι))
    (hJ : Sidon (repaired 0 (Set.range (fun v : α=>tripleEncode triple (.inl v)))
      ((tripleEncode triple) '' (↑J : Set (α⊕ι))))) :
    Fintype.card α≤((univ\J).image (tripleEncode triple)).card := by
  classical
  by_cases h : ∃ i,Sum.inl i∈J
  · obtain ⟨i,hi⟩ := h
    have hb := tripleGraph_survivor_lower triple ht hlin J i hi hJ
    have h1 := hdeg i
    omega
  · rw [Finset.card_image_of_injective _ (tripleEncode_injective triple ht hlin),
      tripleGraph_deleted_count]
    have he : ((univ : Finset α).filter (fun i=>Sum.inl i∉J))=univ := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,iff_true]
      exact fun hi=>h ⟨i,hi⟩
    rw [he,Finset.card_univ]
    omega

/-- The seven-line Fano design, a small exact sharpness control with
minimum degree three. -/
def fanoTriples (P : Fin 7) : Finset (Fin 7) :=
  ![{0,1,2},{0,3,4},{0,5,6},{1,3,5},{1,4,6},{2,3,6},{2,4,5}] P

theorem fanoTriples_card : ∀ P,(fanoTriples P).card=3 := by decide +kernel
theorem fanoTriples_linear : ∀ P Q,P≠Q→(fanoTriples P∩fanoTriples Q).card≤1 := by
  decide +kernel
theorem fanoTriples_degree : ∀ i,tripleDegree fanoTriples i=3 := by decide +kernel

/-- A real integer Sidon repair with seven safe prescribed reflections
has unrestricted optimum seven and optimum nine if an old selected
mark must survive. -/
theorem fano_reflected_exact :
    let f := tripleEncode fanoTriples
    let I := Set.range (fun i : Fin 7=>f (.inl i))
    (∀ J : Finset (Fin 7⊕Fin 7),Sidon (repaired 0 I (f '' (↑J : Set (Fin 7⊕Fin 7)))) →
      7≤((univ\J).image f).card) ∧
    (∃ J : Finset (Fin 7⊕Fin 7),Sidon (repaired 0 I (f '' (↑J : Set (Fin 7⊕Fin 7)))) ∧
      ((univ\J).image f).card=7) ∧
    (∀ (J : Finset (Fin 7⊕Fin 7)) (i : Fin 7),Sum.inl i∈J →
      Sidon (repaired 0 I (f '' (↑J : Set (Fin 7⊕Fin 7)))) →
      9≤((univ\J).image f).card) ∧
    ∃ (J : Finset (Fin 7⊕Fin 7)) (i : Fin 7),Sum.inl i∈J ∧
      Sidon (repaired 0 I (f '' (↑J : Set (Fin 7⊕Fin 7)))) ∧
      ((univ\J).image f).card=9 := by
  classical
  dsimp only
  have hdeg (i : Fin 7) : 1≤tripleDegree fanoTriples i := by rw [fanoTriples_degree]; decide
  refine ⟨?_,?_,?_,?_⟩
  · intro J hJ
    simpa using tripleGraph_optimum_lower fanoTriples fanoTriples_card fanoTriples_linear hdeg J hJ
  · obtain ⟨J,_,hJ,hc⟩ := tripleGraph_no_survivor_attains fanoTriples fanoTriples_card fanoTriples_linear
    exact ⟨J,hJ,by simpa using hc⟩
  · intro J i hi hJ
    have h := tripleGraph_survivor_lower fanoTriples fanoTriples_card fanoTriples_linear J i hi hJ
    simpa [fanoTriples_degree] using h
  · obtain ⟨J,hi,hJ,hc⟩ := tripleGraph_survivor_attains fanoTriples fanoTriples_card fanoTriples_linear 0
    exact ⟨J,0,hi,hJ,by simpa [fanoTriples_degree] using hc⟩

end ReflectedRepair

#print axioms ReflectedRepair.tripleGraph_survivor_decision
#print axioms ReflectedRepair.tripleGraph_optimum_lower
#print axioms ReflectedRepair.fanoTriples_card
#print axioms ReflectedRepair.fanoTriples_linear
#print axioms ReflectedRepair.fanoTriples_degree
#print axioms ReflectedRepair.fano_reflected_exact
