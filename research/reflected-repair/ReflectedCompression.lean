import ReflectedGraph

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Assign small integer coordinates while avoiding a finite family of
nonzero homogeneous hyperplanes. At each coordinate, each constraint
whose last nonzero coefficient is here excludes at most one value. -/
theorem bounded_linear_avoidance {n : ℕ} (F : Finset (Fin n → ℤ))
    (hF : ∀ a∈F, a≠0) (B : ℕ) (hB : F.card<B) :
    ∃ w : Fin n → ℤ, (∀ i, 1≤w i ∧ w i≤(B:ℤ)) ∧
      ∀ a∈F, (∑ i,a i*w i)≠0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro a ha
    exact (hF a ha (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    let G : Finset (Fin n → ℤ) :=
      (F.filter (fun a => a 0=0)).image (fun a i => a i.succ)
    have hGc : G.card≤F.card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hGn : ∀ a∈G, a≠0 := by
      intro a ha hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      apply hF b hb'.1
      funext i
      refine Fin.cases hb'.2 (fun j => ?_) i
      exact congrFun hz j
    obtain ⟨w,hw,hwa⟩ := ih G hGn (lt_of_le_of_lt hGc hB)
    have hex : ∃ t : Fin B, ∀ a∈F, a 0≠0 →
        a 0*((t.val:ℤ)+1)+(∑ i : Fin n,a i.succ*w i)≠0 := by
      by_contra h
      push Not at h
      let f (t : Fin B) := Classical.choose (h t)
      have hf (t : Fin B) := Classical.choose_spec (h t)
      have hle : (Finset.univ : Finset (Fin B)).card≤F.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t _
          exact (hf t).1
        · intro t _ s _ he
          have ht := (hf t).2.2
          have hs := (hf s).2.2
          change f t 0*((t.val:ℤ)+1)+(∑ i : Fin n,f t i.succ*w i)=0 at ht
          change f s 0*((s.val:ℤ)+1)+(∑ i : Fin n,f s i.succ*w i)=0 at hs
          rw [←he] at hs
          have hm : f t 0*((t.val:ℤ)+1)=f t 0*((s.val:ℤ)+1) := by linarith
          have ht' : f t 0≠0 := (hf t).2.1
          have hts := mul_left_cancel₀ ht' hm
          apply Fin.ext
          omega
      simp at hle
      omega
    obtain ⟨t,ht⟩ := hex
    refine ⟨Fin.cons ((t.val:ℤ)+1) w,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have := t.isLt
        omega
      · simpa only [Fin.cons_succ] using hw j
    · intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      by_cases h0 : a 0=0
      · rw [h0,zero_mul,zero_add]
        exact hwa _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩)
      · exact ht a ha h0

/-- Allow both signs on every mark, so preserving pair-sum relations
includes all mixed and reflected collision constraints. -/
def signedMark {κ : Type*} (f : κ → ℤ) (p : Bool × κ) : ℤ :=
  if p.1 then f p.2 else -f p.2

def project {n : ℕ} (w v : Fin n → ℤ) : ℤ := ∑ i, v i*w i

abbrev SignedQuad (κ : Type*) := (Bool×κ) × (Bool×κ) × (Bool×κ) × (Bool×κ)

def collisionForm {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (p : SignedQuad κ) (i : Fin n) : ℤ :=
  signedMark (fun x => v x i) p.1 + signedMark (fun x => v x i) p.2.1 -
    signedMark (fun x => v x i) p.2.2.1 - signedMark (fun x => v x i) p.2.2.2

theorem project_signed {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (w : Fin n → ℤ) (a : Bool×κ) :
    project w (fun i => signedMark (fun x => v x i) a) =
      signedMark (fun x => project w (v x)) a := by
  obtain ⟨b,x⟩ := a
  cases b <;> simp [signedMark,project,neg_mul,Finset.sum_neg_distrib]

theorem project_collision {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (w : Fin n → ℤ) (p : SignedQuad κ) :
    project w (collisionForm v p) =
      signedMark (fun x => project w (v x)) p.1 +
      signedMark (fun x => project w (v x)) p.2.1 -
      signedMark (fun x => project w (v x)) p.2.2.1 -
      signedMark (fun x => project w (v x)) p.2.2.2 := by
  simp only [project,collisionForm,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (project_signed v w p.1) (project_signed v w p.2.1))
      (project_signed v w p.2.2.1)) (project_signed v w p.2.2.2)

/-- A bounded projection preserves all four signed mark relations
exactly, including all relations that were absent. -/
theorem bounded_collision_projection {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) :
    ∃ w : Fin n → ℤ,
      (∀ i,1≤w i ∧ w i≤(((2*Fintype.card κ)^4+1:ℕ):ℤ)) ∧
      ∀ p : SignedQuad κ, project w (collisionForm v p)=0 ↔ collisionForm v p=0 := by
  classical
  let F : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).filter (fun a => a≠0)
  have hF : ∀ a∈F,a≠0 := fun a ha => (Finset.mem_filter.mp ha).2
  have hc : F.card≤(2*Fintype.card κ)^4 := by
    calc
      _ ≤ ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (SignedQuad κ)).card := Finset.card_image_le
      _ = _ := by simp [Fintype.card_prod,pow_succ,mul_assoc]
  obtain ⟨w,hw,havoid⟩ := bounded_linear_avoidance F hF ((2*Fintype.card κ)^4+1) (by omega)
  refine ⟨w,hw,?_⟩
  intro p
  constructor
  · intro hp
    by_contra hz
    exact havoid _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hz⟩) hp
  · intro hz
    rw [hz]
    simp [project]

/-- Polynomial rather than exponential magnitude for bounded digits. -/
theorem project_abs_le {n : ℕ} (w v : Fin n → ℤ) (B : ℤ)
    (hw : ∀ i,1≤w i ∧ w i≤B) (hv : ∀ i,|v i|≤1) :
    |project w v|≤(n:ℤ)*B := by
  unfold project
  calc
    _ ≤ ∑ i, |v i*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n,B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (by have := (hw i).1; omega)]
      have hh := mul_le_mul_of_nonneg_right (hv i) (show 0≤w i by have := (hw i).1; omega)
      simpa using hh.trans (by simpa using (hw i).2)
    _ = _ := by simp

end ReflectedRepair

#print axioms ReflectedRepair.bounded_linear_avoidance
#print axioms ReflectedRepair.project_signed
#print axioms ReflectedRepair.project_collision
#print axioms ReflectedRepair.bounded_collision_projection
#print axioms ReflectedRepair.project_abs_le
