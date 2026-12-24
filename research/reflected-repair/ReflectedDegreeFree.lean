import ReflectedGraphAffine

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- The exact canonical graph relations are the zero coordinate forms. -/
theorem privateEncode_collision_zero {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α) (p : SignedQuad (PrivateMark α ι)) :
    signedMark (privateEncode pair) p.1+signedMark (privateEncode pair) p.2.1 =
      signedMark (privateEncode pair) p.2.2.1+signedMark (privateEncode pair) p.2.2.2 ↔
    collisionForm (vertexRow pair) p=0 ∧ collisionForm (privateRow pair) p=0 := by
  let v (a : PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) :=
    markCoord pair a ((Fintype.equivFin (α⊕ι)).symm i)
  have hv (a : PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) : |v a i|≤1 :=
    markCoord_abs_le_one pair a _
  have hsmall (q : Bool×PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) :
      |signedMark (fun a=>v a i) q|≤1 := by
    obtain ⟨b,a⟩ := q
    cases b <;> simpa [signedMark] using hv a i
  have hc (i : Fin (Fintype.card (α⊕ι))) : |collisionForm v p i|<5 := by
    have h1 := abs_le.mp (hsmall p.1 i)
    have h2 := abs_le.mp (hsmall p.2.1 i)
    have h3 := abs_le.mp (hsmall p.2.2.1 i)
    have h4 := abs_le.mp (hsmall p.2.2.2 i)
    unfold collisionForm
    exact abs_lt.mpr ⟨by omega,by omega⟩
  let w₀ : Fin (Fintype.card (α⊕ι)) → ℤ := fun i=>5^i.val
  have hrad : project w₀ (collisionForm v p)=0 ↔ collisionForm v p=0 := by
    constructor
    · intro h
      exact funext (radix_zero _ hc h)
    · intro h
      rw [h]
      simp [project]
  have hsign := project_collision v w₀ p
  change project w₀ (collisionForm v p)=
    signedMark (privateEncode pair) p.1+signedMark (privateEncode pair) p.2.1-
    signedMark (privateEncode pair) p.2.2.1-signedMark (privateEncode pair) p.2.2.2 at hsign
  have he : collisionForm v p=0 ↔
      collisionForm (vertexRow pair) p=0 ∧ collisionForm (privateRow pair) p=0 := by
    constructor
    · intro h
      constructor
      · funext i
        have hh := congrFun h (Fintype.equivFin (α⊕ι) (.inl ((Fintype.equivFin α).symm i)))
        simpa [collisionForm,v,vertexRow] using hh
      · funext i
        have hh := congrFun h (Fintype.equivFin (α⊕ι) (.inr ((Fintype.equivFin ι).symm i)))
        simpa [collisionForm,v,privateRow] using hh
    · rintro ⟨hV,hP⟩
      funext i
      rcases h : (Fintype.equivFin (α⊕ι)).symm i with j | P
      · have hh := congrFun hV (Fintype.equivFin α j)
        simpa [collisionForm,v,vertexRow,h] using hh
      · have hh := congrFun hP (Fintype.equivFin ι P)
        simpa [collisionForm,v,privateRow,h] using hh
  rw [←he,←hrad]
  omega

/-- Universal cubic projection with no maximum-degree premise. -/
theorem privateGraph_degree_free_projection {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α)
    (hp : ∀ P,(pair P).card=2) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a,|f a|≤(3:ℤ)*(16*(2*((Fintype.card (PrivateMark α ι):ℤ)+1))^3+1)) ∧
      ∀ p : SignedQuad (PrivateMark α ι),
        signedMark f p.1+signedMark f p.2.1 =
          signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
        signedMark (privateEncode pair) p.1+signedMark (privateEncode pair) p.2.1 =
          signedMark (privateEncode pair) p.2.2.1+signedMark (privateEncode pair) p.2.2.2 := by
  classical
  let M := Fintype.card (PrivateMark α ι)
  let B := 16*(2*(M+1))^3+1
  have hBp : 0<B := by dsimp [B]; positivity
  have hMN : Fintype.card α≤M := by simp [M,Fintype.card_sum]
  obtain ⟨wv,hwv,hv⟩ := bounded_unit_projection (Fintype.card α)
  have hVb : 8*(2*(Fintype.card α+1))^3+1≤B := by
    dsimp [B]
    gcongr <;> norm_num
  have hwVB (i : Fin (Fintype.card α)) : 1≤wv i ∧ wv i≤(B:ℤ) :=
    ⟨(hwv i).1,(hwv i).2.trans (by exact_mod_cast hVb)⟩
  let v := affineGraphRow pair wv
  let F := collisionForms v
  have hF : ∀ a∈F,a≠0 := fun a ha=>(Finset.mem_filter.mp ha).2
  have hB (i : Fin (Fintype.card ι)) : (firstBucket F i.castSucc).card<B := by
    have h := collision_bucket_card_le v i.castSucc
    have h' := affineGraph_active_four pair wv i
    change (activeLetters v i.castSucc).card≤4 at h'
    have hc : (firstBucket F i.castSucc).card≤16*(2*M)^3 := by
      exact h.trans (by dsimp [M]; gcongr <;> omega)
    apply lt_of_le_of_lt hc
    dsimp [B]
    apply Nat.lt_succ_of_le
    gcongr
    omega
  obtain ⟨wa,hwa,hwl,havoid⟩ := bounded_bucket_fixed_last F hF B hBp hB
  have ha (p : SignedQuad (PrivateMark α ι)) :
      project wa (collisionForm v p)=0 ↔ collisionForm v p=0 := by
    constructor
    · intro h
      by_contra hz
      exact havoid _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hz⟩) h
    · intro h
      rw [h]
      simp [project]
  let f := fun a=>project wa (v a)
  let wp := fun (i : Fin (Fintype.card ι))=>wa i.castSucc
  have hsplit (a : PrivateMark α ι) :
      f a=project wp (privateRow pair a)+project wv (vertexRow pair a) := by
    change (∑ i,affineGraphRow pair wv a i*wa i)=_
    rw [Fin.sum_univ_castSucc]
    simp [affineGraphRow,hwl,wp,project]
  refine ⟨f,?_,?_⟩
  · intro a
    have hP := project_abs_le_l1 wp (privateRow pair a) (B:ℤ) (fun i=>hwa i.castSucc)
    have hV := project_abs_le_l1 wv (vertexRow pair a) (B:ℤ) hwVB
    have hPsum : (∑ i,|privateRow pair a i|)=∑ j : ι,|markCoord pair a (.inr j)| := by
      apply Fintype.sum_equiv (Fintype.equivFin ι).symm
      intro i
      rfl
    have hVsum : (∑ i,|vertexRow pair a i|)=∑ j : α,|markCoord pair a (.inl j)| := by
      apply Fintype.sum_equiv (Fintype.equivFin α).symm
      intro i
      rfl
    have hL := markCoord_l1_le_three pair hp a
    rw [Fintype.sum_sum_type,←hPsum,←hVsum] at hL
    have hBound : |f a|≤3*(B:ℤ) := by
      rw [hsplit]
      calc
        _ ≤ |project wp (privateRow pair a)|+|project wv (vertexRow pair a)| := abs_add_le _ _
        _ ≤ (B:ℤ)*(∑ i,|privateRow pair a i|)+(B:ℤ)*(∑ i,|vertexRow pair a i|) :=
          add_le_add hP hV
        _ = (B:ℤ)*((∑ i,|vertexRow pair a i|)+(∑ i,|privateRow pair a i|)) := by ring
        _ ≤ (B:ℤ)*3 := mul_le_mul_of_nonneg_left hL (by positivity)
        _ = _ := by ring
    simpa [B,M] using hBound
  · intro p
    have h := project_collision v wa p
    change project wa (collisionForm v p)=
      signedMark f p.1+signedMark f p.2.1-signedMark f p.2.2.1-signedMark f p.2.2.2 at h
    have hs : signedMark f p.1+signedMark f p.2.1 =
        signedMark f p.2.2.1+signedMark f p.2.2.2 ↔ project wa (collisionForm v p)=0 := by omega
    exact hs.trans ((ha p).trans ((affineGraph_zero_iff pair hp wv hv p).trans
      (privateEncode_collision_zero pair p).symm))

/-- Degree-free graph decision embedding, preserving the entire repair relation. -/
theorem privateGraph_degree_free_decision {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α)
    (hp : ∀ P,(pair P).card=2) (hinj : Function.Injective pair) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a,|f a|≤(3:ℤ)*(16*(2*((Fintype.card (PrivateMark α ι):ℤ)+1))^3+1)) ∧
      Function.Injective f ∧ Sidon (Set.range f) ∧
      (∀ a,-f a∉Set.range f) ∧ (∀ a,Sidon (insert (-f a) (Set.range f))) ∧
      ∀ t : ℕ,
      (∃ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ∧
        ((univ \ J).image f).card≤2*Fintype.card ι-1+t) ↔
      (∃ C : Finset α, (∀ P,∃ i∈pair P,i∈C) ∧ C.card≤t) := by
  classical
  obtain ⟨f,hb,hfg⟩ := privateGraph_degree_free_projection pair hp
  obtain ⟨hf,hA,hd,hs,hR⟩ := privateGraph_semantics_of_signed pair hp hinj f hfg
  exact ⟨f,hb,hf,hA,hd,hs,privateGraph_decision_of_semantics pair f hf hR⟩

end ReflectedRepair

#print axioms ReflectedRepair.privateEncode_collision_zero
#print axioms ReflectedRepair.privateGraph_degree_free_projection
#print axioms ReflectedRepair.privateGraph_degree_free_decision
