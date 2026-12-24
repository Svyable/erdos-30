import ReflectedCompression

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Tail-first greedy assignment: each form is charged only to its
first nonzero coordinate, i.e. the last coordinate assigned. -/
noncomputable def firstBucket {n : ℕ} (F : Finset (Fin n → ℤ)) (i : Fin n) : Finset (Fin n → ℤ) := by
  classical
  exact F.filter (fun a => a i≠0 ∧ ∀ j : Fin n, j < i → a j=0)

theorem firstBucket_tail_card {n : ℕ} (F : Finset (Fin (n+1) → ℤ)) (j : Fin n) :
    (firstBucket ((F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)) j).card ≤
      (firstBucket F j.succ).card := by
  classical
  let G : Finset (Fin n → ℤ) := (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
  have hsub : firstBucket G j ⊆ (firstBucket F j.succ).image (fun a i=>a i.succ) := by
    intro a ha
    unfold firstBucket at ha
    obtain ⟨haG,hanon,haz⟩ := Finset.mem_filter.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp haG
    obtain ⟨hbF,hb0⟩ := Finset.mem_filter.mp hb
    apply Finset.mem_image.mpr
    refine ⟨b,Finset.mem_filter.mpr ⟨hbF,hanon,?_⟩,rfl⟩
    intro k hk
    revert hk
    refine Fin.cases ?_ (fun l => ?_) k
    · intro _
      exact hb0
    · intro hl
      exact haz l (by omega)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The coordinate height depends on the largest individual bucket,
rather than on the total number of nonzero forms. -/
theorem bounded_bucket_avoidance {n : ℕ} (F : Finset (Fin n → ℤ))
    (hF : ∀ a∈F,a≠0) (B : ℕ) (hB : ∀ i,(firstBucket F i).card<B) :
    ∃ w : Fin n → ℤ, (∀ i,1≤w i ∧ w i≤(B:ℤ)) ∧
      ∀ a∈F,(∑ i,a i*w i)≠0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
    intro a ha
    exact (hF a ha (funext (fun i=>Fin.elim0 i))).elim
  | succ n ih =>
    let G : Finset (Fin n → ℤ) :=
      (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
    have hGn : ∀ a∈G,a≠0 := by
      intro a ha hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      apply hF b hb'.1
      funext i
      refine Fin.cases hb'.2 (fun j=>?_ ) i
      exact congrFun hz j
    have hGc (i : Fin n) : (firstBucket G i).card<B :=
      (firstBucket_tail_card F i).trans_lt (hB i.succ)
    obtain ⟨w,hw,hwa⟩ := ih G hGn hGc
    let F0 := F.filter (fun a=>a 0≠0)
    have hF0 : F0 = firstBucket F 0 := by
      ext a
      simp [F0,firstBucket]
    have hF0c : F0.card<B := by rw [hF0]; exact hB 0
    have hex : ∃ t : Fin B, ∀ a∈F0,
        a 0*((t.val:ℤ)+1)+(∑ i : Fin n,a i.succ*w i)≠0 := by
      by_contra h
      push Not at h
      let f (t : Fin B) := Classical.choose (h t)
      have hf (t : Fin B) := Classical.choose_spec (h t)
      have hle : (Finset.univ : Finset (Fin B)).card≤F0.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t _
          exact (hf t).1
        · intro t _ s _ he
          have ht := (hf t).2
          have hs := (hf s).2
          change f t 0*((t.val:ℤ)+1)+(∑ i : Fin n,f t i.succ*w i)=0 at ht
          change f s 0*((s.val:ℤ)+1)+(∑ i : Fin n,f s i.succ*w i)=0 at hs
          rw [←he] at hs
          have hm : f t 0*((t.val:ℤ)+1)=f t 0*((s.val:ℤ)+1) := by linarith
          have hn : f t 0≠0 := (Finset.mem_filter.mp (hf t).1).2
          have hts := mul_left_cancel₀ hn hm
          apply Fin.ext
          omega
      simp at hle
      omega
    obtain ⟨t,ht⟩ := hex
    refine ⟨Fin.cons ((t.val:ℤ)+1) w,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_ ) i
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
      · exact ht a (Finset.mem_filter.mpr ⟨ha,h0⟩)

/-- Absolute value of the projection is controlled by the actual L1
size of the mark, not the ambient dimension. -/
theorem project_abs_le_l1 {n : ℕ} (w v : Fin n → ℤ) (B : ℤ)
    (hw : ∀ i,1≤w i ∧ w i≤B) :
    |project w v|≤B*(∑ i,|v i|) := by
  unfold project
  calc
    _ ≤ ∑ i, |v i*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,B*|v i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show 0≤w i by have := (hw i).1; omega),mul_comm (|v i|)]
      exact mul_le_mul_of_nonneg_right (hw i).2 (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end ReflectedRepair

#print axioms ReflectedRepair.firstBucket_tail_card
#print axioms ReflectedRepair.bounded_bucket_avoidance
#print axioms ReflectedRepair.project_abs_le_l1


namespace ReflectedRepair

/-- The set of nonzero linear forms corresponding to distinct signed
pair sums. -/
noncomputable def collisionForms {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).filter (fun a=>a≠0)

def activeLetters {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (i : Fin n) : Finset (Bool×κ) :=
  Finset.univ.filter (fun a => signedMark (fun x=>v x i) a≠0)

/-- Cubic counting of possible forms with a given nonzero coordinate:
some one of their four letters must be active at that coordinate. -/
theorem collision_bucket_card_le {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (i : Fin n) :
    (firstBucket (collisionForms v) i).card ≤
      4*(activeLetters v i).card*(2*Fintype.card κ)^3 := by
  classical
  let E := activeLetters v i
  let U : Finset (Bool×κ) := univ
  let T1 := E ×ˢ U ×ˢ U ×ˢ U
  let T2 := U ×ˢ E ×ˢ U ×ˢ U
  let T3 := U ×ˢ U ×ˢ E ×ˢ U
  let T4 := U ×ˢ U ×ˢ U ×ˢ E
  let T := T1 ∪ T2 ∪ T3 ∪ T4
  have hsub : firstBucket (collisionForms v) i ⊆ T.image (collisionForm v) := by
    intro a ha
    unfold firstBucket at ha
    obtain ⟨haF,hane,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨ham,_⟩ := Finset.mem_filter.mp haF
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp ham
    apply Finset.mem_image.mpr
    refine ⟨p,?_,he⟩
    by_cases h1 : p.1∈E
    · simp [T,T1,U,h1]
    by_cases h2 : p.2.1∈E
    · simp [T,T2,U,h2]
    by_cases h3 : p.2.2.1∈E
    · simp [T,T3,U,h3]
    by_cases h4 : p.2.2.2∈E
    · simp [T,T4,U,h4]
    exfalso
    apply hane
    rw [←he]
    have e1 : signedMark (fun x=>v x i) p.1=0 := by simpa [E,activeLetters] using h1
    have e2 : signedMark (fun x=>v x i) p.2.1=0 := by simpa [E,activeLetters] using h2
    have e3 : signedMark (fun x=>v x i) p.2.2.1=0 := by simpa [E,activeLetters] using h3
    have e4 : signedMark (fun x=>v x i) p.2.2.2=0 := by simpa [E,activeLetters] using h4
    simp [collisionForm,e1,e2,e3,e4]
  have hT : T.card≤T1.card+T2.card+T3.card+T4.card := by
    have h1 := Finset.card_union_le T1 T2
    have h2 := Finset.card_union_le (T1∪T2) T3
    have h3 := Finset.card_union_le (T1∪T2∪T3) T4
    change (T1∪T2∪T3∪T4).card≤_
    omega
  calc
    _ ≤ (T.image (collisionForm v)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ _ := hT
    _ = _ := by simp [T1,T2,T3,T4,U,E,Finset.card_product,Fintype.card_prod,pow_succ] <;> ring

/-- If each column has at most C active signed letters, the generic
greedy embedding needs only cubic coordinate weights. -/
theorem bounded_sparse_collision_projection {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (C : ℕ) (hC : ∀ i,(activeLetters v i).card≤C) :
    ∃ w : Fin n → ℤ,
      (∀ i,1≤w i ∧ w i≤((4*C*(2*Fintype.card κ)^3+1:ℕ):ℤ)) ∧
      ∀ p : SignedQuad κ, project w (collisionForm v p)=0 ↔ collisionForm v p=0 := by
  classical
  let F := collisionForms v
  have hF : ∀ a∈F,a≠0 := fun a ha=>(Finset.mem_filter.mp ha).2
  have hB (i : Fin n) : (firstBucket F i).card<4*C*(2*Fintype.card κ)^3+1 := by
    change (firstBucket (collisionForms v) i).card < 4*C*(2*Fintype.card κ)^3+1
    exact Nat.lt_succ_of_le ((collision_bucket_card_le v i).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hC i))))
  obtain ⟨w,hw,ha⟩ := bounded_bucket_avoidance F hF _ hB
  refine ⟨w,hw,?_⟩
  intro p
  constructor
  · intro h
    by_contra hz
    exact ha _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hz⟩) h
  · intro h
    rw [h]
    simp [project]

end ReflectedRepair

#print axioms ReflectedRepair.collision_bucket_card_le
#print axioms ReflectedRepair.bounded_sparse_collision_projection
