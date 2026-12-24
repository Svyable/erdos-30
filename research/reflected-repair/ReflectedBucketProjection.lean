import ReflectedCompression

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Tail-first greedy assignment: each form is charged only to its
first nonzero coordinate, i.e. the last coordinate assigned. -/
def firstBucket {n : ℕ} (F : Finset (Fin n → ℤ)) (i : Fin n) : Finset (Fin n → ℤ) :=
  F.filter (fun a => a i≠0 ∧ ∀ j : Fin n, j<i → a j=0)

theorem firstBucket_tail_card {n : ℕ} (F : Finset (Fin (n+1) → ℤ)) (j : Fin n) :
    (firstBucket ((F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)) j).card ≤
      (firstBucket F j.succ).card := by
  classical
  let G : Finset (Fin n → ℤ) := (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
  have hsub : firstBucket G j ⊆ (firstBucket F j.succ).image (fun a i=>a i.succ) := by
    intro a ha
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
      exact haz l (by exact Fin.lt_of_succ_lt_succ hl)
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
    have hF0c : F0.card<B := hF0 ▸ hB 0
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
