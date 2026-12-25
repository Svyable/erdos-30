/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationBins

namespace SidonLagSplit
open Finset

/-- The integer box [0,N] and the endpoints of all length-H windows
that meet it. Every mark belongs to exactly H shifted windows. -/
def markBox (N : ℕ) : Finset ℤ := Icc 0 (N:ℤ)

def windowIndices (N H : ℕ) : Finset ℤ :=
  Icc 0 ((N:ℤ)+H-1)

def markWindow (H : ℕ) (a : ℤ) : Finset ℤ :=
  Icc a (a+(H:ℤ)-1)

def activeMarks (A : Finset ℤ) (H : ℕ) (t : ℤ) : Finset ℤ :=
  A.filter fun a=>t∈markWindow H a

def windowCount (A : Finset ℤ) (H : ℕ) (t : ℤ) : ℕ :=
  (activeMarks A H t).card

theorem markBox_card (N : ℕ) : (markBox N).card=N+1 := by
  unfold markBox
  rw [Int.card_Icc]
  have he : (N:ℤ)+1-0=((N+1:ℕ):ℤ) := by omega
  exact congrArg Int.toNat he

theorem windowIndices_card (N H : ℕ) : (windowIndices N H).card=N+H := by
  unfold windowIndices
  rw [Int.card_Icc]
  have he : (N:ℤ)+H-1+1-0=((N+H:ℕ):ℤ) := by omega
  exact congrArg Int.toNat he

theorem markWindow_card (H : ℕ) (a : ℤ) : (markWindow H a).card=H := by
  unfold markWindow
  rw [Int.card_Icc]
  have he : a+(H:ℤ)-1+1-a=(H:ℤ) := by omega
  exact congrArg Int.toNat he

theorem markWindow_subset_indices {N H : ℕ} {a : ℤ} (ha : a∈markBox N) :
    markWindow H a⊆ windowIndices N H := by
  intro t ht
  obtain ⟨ha0,haN⟩ := mem_Icc.mp ha
  obtain ⟨ht0,htN⟩ := mem_Icc.mp ht
  exact mem_Icc.mpr ⟨by omega,by omega⟩

/-- Exact first moment, on any endpoint set that contains every
mark's full window. This also supplies restricted interval counts. -/
theorem windowCount_sum_cover (A W : Finset ℤ) (H : ℕ)
    (hcover : ∀ a∈A,markWindow H a⊆ W) :
    ∑ t∈W,windowCount A H t=A.card*H := by
  calc
    _ = ∑ t∈W,∑ a∈A,if t∈markWindow H a then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      exact filter_card_sum_ones _ _
    _ = ∑ a∈A,∑ t∈W,if t∈markWindow H a then 1 else 0 := sum_comm
    _ = ∑ a∈A,H := by
      apply sum_congr rfl
      intro a ha
      rw [←filter_card_sum_ones]
      have he : W.filter (fun t=>t∈markWindow H a)=markWindow H a := by
        ext t
        simp only [mem_filter]
        exact ⟨fun h=>h.2,fun h=>⟨hcover a ha h,h⟩⟩
      rw [he,markWindow_card]
    _ = _ := by simp

theorem windowCount_sum {A : Finset ℤ} {N H : ℕ}
    (hbox : A⊆ markBox N) :
    ∑ t∈windowIndices N H,windowCount A H t=A.card*H :=
  windowCount_sum_cover A (windowIndices N H) H (fun a ha=>markWindow_subset_indices (a:=a) (hbox ha))

private theorem markWindow_inter_card {u v : ℤ} {H : ℕ} (huv : u<v) :
    (markWindow H u∩markWindow H v).card=H-(v-u).toNat := by
  have he : markWindow H u∩markWindow H v=Icc v (u+(H:ℤ)-1) := by
    ext t
    simp only [markWindow,mem_inter,mem_Icc]
    constructor
    · rintro ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      exact ⟨h3,h2⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨by omega,h2⟩,⟨h1,by omega⟩⟩
  rw [he,Int.card_Icc]
  omega

private theorem sorted_active_pairs (A : Finset ℤ) (H : ℕ) (t : ℤ) :
    sortedPairs (activeMarks A H t)=
      (sortedPairs A).filter fun uv=>t∈markWindow H uv.1 ∧ t∈markWindow H uv.2 := by
  ext uv
  simp only [sortedPairs,activeMarks,mem_filter,mem_product]
  tauto

/-- Exact double count of the overlap budget; the triangular weight is
paid once per actual positive difference owner. -/
theorem windowCount_pair_sum {A : Finset ℤ} {N H : ℕ} (hbox : A⊆ markBox N) :
    ∑ t∈windowIndices N H,(windowCount A H t).choose 2=
      ∑ uv∈sortedPairs A,(H-(diffOf uv).toNat) := by
  let W := windowIndices N H
  calc
    _ = ∑ t∈W,∑ uv∈sortedPairs A,
        if t∈markWindow H uv.1 ∧ t∈markWindow H uv.2 then 1 else 0 := by
      apply sum_congr rfl
      intro t ht
      unfold windowCount
      rw [←sortedPairs_card,sorted_active_pairs,filter_card_sum_ones]
    _ = ∑ uv∈sortedPairs A,∑ t∈W,
        if t∈markWindow H uv.1 ∧ t∈markWindow H uv.2 then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro uv huv
      obtain ⟨hm,hlt⟩ := mem_filter.mp huv
      obtain ⟨hu,hv⟩ := mem_product.mp hm
      rw [←filter_card_sum_ones]
      have he : W.filter (fun t=>t∈markWindow H uv.1 ∧ t∈markWindow H uv.2)=
          markWindow H uv.1∩markWindow H uv.2 := by
        ext t
        simp only [mem_filter,mem_inter]
        exact ⟨fun h=>h.2,fun h=>⟨markWindow_subset_indices (hbox hu) h.1,h⟩⟩
      rw [he]
      exact markWindow_inter_card hlt

private def gapIndex (uv : ℤ×ℤ) : ℕ := (diffOf uv).toNat-1

private theorem positive_gap {A : Finset ℤ} {uv : ℤ×ℤ} (huv : uv∈sortedPairs A) :
    0<diffOf uv := by
  have h := (mem_filter.mp huv).2
  change uv.1<uv.2 at h
  unfold diffOf
  omega

private theorem gapIndex_inj {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    Set.InjOn gapIndex (sortedPairs A:Set (ℤ×ℤ)) := by
  intro uv huv ce hce he
  have h1 := positive_gap huv
  have h2 := positive_gap hce
  unfold gapIndex at he
  exact diffOf_inj hS huv hce (by omega)

theorem sidon_overlap_budget {A : Finset ℤ} (H : ℕ)
    (hS : Sidon (fun m=>m∈A)) :
    2*(∑ uv∈sortedPairs A,(H-(diffOf uv).toNat))≤ H*(H-1) := by
  let F := (sortedPairs A).filter fun uv=>gapIndex uv<H
  have he : (∑ uv∈sortedPairs A,(H-(diffOf uv).toNat))=
      ∑ uv∈F,(H-1-gapIndex uv) := by
    unfold F
    rw [sum_filter]
    apply sum_congr rfl
    intro uv huv
    have hpos := positive_gap huv
    by_cases h : gapIndex uv<H
    · rw [ite_eq_left h]
      unfold gapIndex
      omega
    · rw [ite_eq_right h]
      unfold gapIndex at h
      omega
  have hinj : Set.InjOn gapIndex (F:Set (ℤ×ℤ)) :=
    fun uv huv ce hce h=>gapIndex_inj hS (mem_filter.mp huv).1 (mem_filter.mp hce).1 h
  have hsub : F.image gapIndex⊆ range H := by
    intro i hi
    obtain ⟨uv,huv,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp huv).2
  have hh := sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _=>Nat.zero_le (H-1-i))
  rw [sum_image hinj] at hh
  have href := sum_range_reflect (fun i : ℕ=>i) H
  have hid := sum_range_id_mul_two H
  rw [he]
  omega

private theorem pow_two_choose (n : ℕ) : n^2=n+2*n.choose 2 := by
  rw [twice_choose_two]
  cases n with
  | zero => decide
  | succ n => simp only [Nat.succ_sub_one]; ring

/-- Cilleruelo's classical sliding-window second-moment inequality;
the exact overlap weight is obtained by distinct old differences. -/
theorem windowCount_second_moment {A : Finset ℤ} {N H : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) :
    ∑ t∈windowIndices N H,(windowCount A H t)^2≤ A.card*H+H*(H-1) := by
  simp only [pow_two_choose,sum_add_distrib,←mul_sum]
  rw [windowCount_sum hbox,windowCount_pair_sum hbox]
  have hh := sidon_overlap_budget H hS
  omega

#print axioms windowCount_sum
#print axioms windowCount_pair_sum
#print axioms sidon_overlap_budget
#print axioms windowCount_second_moment


/-- Sharp second-moment control for a perfect four-mark ruler, and an
explicit repeated-difference control that violates the Sidon budget. -/
theorem window_moment_controls :
    (∑ t∈windowIndices 6 7,(windowCount ({0,1,4,6}:Finset ℤ) 7 t)^2)=70 ∧
    (∑ t∈windowIndices 2 2,(windowCount ({0,1,2}:Finset ℤ) 2 t)^2)=10 ∧ 8<10 := by
  decide +kernel

#print axioms window_moment_controls

end SidonLagSplit
