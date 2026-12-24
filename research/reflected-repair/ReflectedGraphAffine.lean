import ReflectedAffineBuckets

open Finset
open scoped BigOperators
namespace ReflectedRepair

noncomputable def vertexRow {α ι : Type*} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (pair : ι→Finset α) (a : PrivateMark α ι) (i : Fin (Fintype.card α)) : ℤ :=
  markCoord pair a (.inl ((Fintype.equivFin α).symm i))

noncomputable def privateRow {α ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (pair : ι→Finset α) (a : PrivateMark α ι) (i : Fin (Fintype.card ι)) : ℤ :=
  markCoord pair a (.inr ((Fintype.equivFin ι).symm i))

def coeffSign (b : Bool) : ℤ := if b then 1 else -1

theorem signedMark_coeffSign {κ : Type*} (f : κ→ℤ) (a : Bool×κ) :
    signedMark f a=coeffSign a.1*f a.2 := by
  obtain ⟨b,x⟩ := a
  cases b <;> simp [signedMark,coeffSign]

theorem abs_coeffSign (b : Bool) : |coeffSign b|=1 := by cases b <;> simp [coeffSign]

def collisionWeight {κ : Type*} [DecidableEq κ] (p : SignedQuad κ) (z : κ) : ℤ :=
  fourWeight p.1.2 p.2.1.2 p.2.2.1.2 p.2.2.2.2
    (coeffSign p.1.1) (coeffSign p.2.1.1) (-coeffSign p.2.2.1.1)
    (-coeffSign p.2.2.2.1) z

theorem collisionWeight_l1 {κ : Type*} [Fintype κ] [DecidableEq κ] (p : SignedQuad κ) :
    (∑ z,|collisionWeight p z|)≤4 := by
  unfold collisionWeight
  have h := fourWeight_abs_sum_le p.1.2 p.2.1.2 p.2.2.1.2 p.2.2.2.2
    (coeffSign p.1.1) (coeffSign p.2.1.1) (-coeffSign p.2.2.1.1) (-coeffSign p.2.2.2.1)
  simpa [abs_coeffSign] using h

theorem collisionForm_weighted {κ : Type*} [Fintype κ] [DecidableEq κ] {n : ℕ}
    (v : κ→Fin n→ℤ) (p : SignedQuad κ) (i : Fin n) :
    collisionForm v p i = ∑ z,collisionWeight p z*v z i := by
  simp [collisionForm,collisionWeight,fourWeight,pointWeight,add_mul,Finset.sum_add_distrib,
    mul_ite,ite_mul,Finset.sum_ite_eq',signedMark_coeffSign,sub_eq_add_neg]

theorem vertex_collision_l1 {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α)
    (hp : ∀ P,(pair P).card=2) (p : SignedQuad (PrivateMark α ι))
    (hP : collisionForm (privateRow pair) p=0) :
    (∑ i,|collisionForm (vertexRow pair) p i|)≤4 := by
  let w := collisionWeight p
  have haux (P : ι) : (∑ z,w z*markCoord pair z (.inr P))=0 := by
    have h := congrFun hP (Fintype.equivFin ι P)
    rw [collisionForm_weighted] at h
    simpa [w,privateRow] using h
  have he : (∑ i,|collisionForm (vertexRow pair) p i|)=
      ∑ j : α, |∑ z,w z*markCoord pair z (.inl j)| := by
    apply Fintype.sum_equiv (Fintype.equivFin α).symm
    intro i
    rw [collisionForm_weighted]
    rfl
  rw [he]
  exact (markCoord_vertex_l1_of_private_zero pair hp w haux).trans (collisionWeight_l1 p)

noncomputable def affineGraphRow {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq α] [DecidableEq ι]
    (pair : ι→Finset α) (wv : Fin (Fintype.card α)→ℤ) (a : PrivateMark α ι) :
    Fin (Fintype.card ι+1)→ℤ :=
  Fin.snoc (privateRow pair a) (project wv (vertexRow pair a))

theorem affineGraph_active_four {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α)
    (wv : Fin (Fintype.card α)→ℤ) (i : Fin (Fintype.card ι)) :
    (activeLetters (affineGraphRow pair wv) i.castSucc).card≤4 := by
  classical
  let P := (Fintype.equivFin ι).symm i
  let V : Finset (PrivateMark α ι) := {Sum.inr (Sum.inl P),Sum.inr (Sum.inr P)}
  have he : activeLetters (affineGraphRow pair wv) i.castSucc =
      (univ : Finset Bool) ×ˢ V := by
    ext a
    obtain ⟨b,x⟩ := a
    simp only [activeLetters,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,
      affineGraphRow,Fin.snoc_castSucc,privateRow]
    cases b <;> rcases x with j | (Q | Q) <;> simp [V,P,signedMark,markCoord]
  rw [he,Finset.card_product,Finset.card_univ]
  have h := Finset.card_insert_le (a:= (Sum.inr (Sum.inl P) : PrivateMark α ι))
    (s:={Sum.inr (Sum.inr P)})
  simp only [Finset.card_singleton] at h
  change 2*V.card≤4
  change V.card≤1+1 at h
  omega

theorem affineGraph_zero_iff {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι→Finset α)
    (hp : ∀ P,(pair P).card=2)
    (wv : Fin (Fintype.card α)→ℤ)
    (hv : ∀ a : Fin (Fintype.card α)→ℤ,(∑ i,|a i|)≤4 →
      (project wv a=0 ↔ a=0))
    (p : SignedQuad (PrivateMark α ι)) :
    collisionForm (affineGraphRow pair wv) p=0 ↔
      collisionForm (vertexRow pair) p=0 ∧ collisionForm (privateRow pair) p=0 := by
  have hcast (i : Fin (Fintype.card ι)) :
      collisionForm (affineGraphRow pair wv) p i.castSucc=collisionForm (privateRow pair) p i := by
    simp [collisionForm,affineGraphRow]
  have hlast :
      collisionForm (affineGraphRow pair wv) p (Fin.last _) = project wv (collisionForm (vertexRow pair) p) := by
    rw [project_collision]
    simp [collisionForm,affineGraphRow]
  constructor
  · intro hz
    have hP : collisionForm (privateRow pair) p=0 := by
      funext i
      rw [←hcast,hz]
      rfl
    have hV : project wv (collisionForm (vertexRow pair) p)=0 := by rw [←hlast,hz]; rfl
    exact ⟨(hv _ (vertex_collision_l1 pair hp p hP)).mp hV,hP⟩
  · rintro ⟨hV,hP⟩
    funext i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rw [hlast,hV]
      simp [project]
    · rw [hcast,hP]
      rfl

end ReflectedRepair

#print axioms ReflectedRepair.collisionWeight_l1
#print axioms ReflectedRepair.collisionForm_weighted
#print axioms ReflectedRepair.vertex_collision_l1
#print axioms ReflectedRepair.affineGraph_active_four
#print axioms ReflectedRepair.affineGraph_zero_iff
