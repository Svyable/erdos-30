import ReflectedVertexCancellation

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- Affine version: the last coordinate is fixed to one, so constant
terms alone cost no forbidden choices. -/
theorem bounded_bucket_fixed_last {n : ℕ} (F : Finset (Fin (n+1) → ℤ))
    (hF : ∀ a∈F,a≠0) (B : ℕ) (hBp : 0<B)
    (hB : ∀ i : Fin n,(firstBucket F i.castSucc).card<B) :
    ∃ w : Fin (n+1) → ℤ, (∀ i,1≤w i ∧ w i≤(B:ℤ)) ∧
      w (Fin.last n)=1 ∧ ∀ a∈F,(∑ i,a i*w i)≠0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun _=>1,fun _=>⟨le_rfl,show (1:ℤ)≤(B:ℤ) by omega⟩,rfl,?_⟩
    intro a ha hz
    apply hF a ha
    funext i
    fin_cases i
    simpa using hz
  | succ n ih =>
    let G : Finset (Fin (n+1) → ℤ) :=
      (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
    have hGn : ∀ a∈G,a≠0 := by
      intro a ha hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      apply hF b hb'.1
      funext i
      refine Fin.cases hb'.2 (fun j=>?_ ) i
      exact congrFun hz j
    have hGc (i : Fin n) : (firstBucket G i.castSucc).card<B := by
      apply (firstBucket_tail_card F i.castSucc).trans_lt
      exact hB i.succ
    obtain ⟨w,hw,hwl,hwa⟩ := ih G hGn hGc
    let F0 := F.filter (fun a=>a 0≠0)
    have hF0 : F0 = firstBucket F 0 := by
      ext a
      simp [F0,firstBucket]
    have hF0c : F0.card<B := by rw [hF0]; exact hB 0
    have hex : ∃ t : Fin B, ∀ a∈F0,
        a 0*((t.val:ℤ)+1)+(∑ i : Fin (n+1),a i.succ*w i)≠0 := by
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
          change f t 0*((t.val:ℤ)+1)+(∑ i : Fin (n+1),f t i.succ*w i)=0 at ht
          change f s 0*((s.val:ℤ)+1)+(∑ i : Fin (n+1),f s i.succ*w i)=0 at hs
          rw [←he] at hs
          have hm : f t 0*((t.val:ℤ)+1)=f t 0*((s.val:ℤ)+1) := by linarith
          have hn : f t 0≠0 := (Finset.mem_filter.mp (hf t).1).2
          have hts := mul_left_cancel₀ hn hm
          apply Fin.ext
          omega
      simp at hle
      omega
    obtain ⟨t,ht⟩ := hex
    refine ⟨Fin.cons ((t.val:ℤ)+1) w,?_,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp only [Fin.cons_zero]
        have := t.isLt
        omega
      · simpa only [Fin.cons_succ] using hw j
    · change w (Fin.last n)=1
      exact hwl
    · intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      by_cases h0 : a 0=0
      · rw [h0,zero_mul,zero_add]
        exact hwa _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩)
      · exact ht a (Finset.mem_filter.mpr ⟨ha,h0⟩)


end ReflectedRepair

#print axioms ReflectedRepair.bounded_bucket_fixed_last
