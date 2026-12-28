/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationWindows

namespace SidonLagSplit
open Finset

def windowMean (A : Finset ℤ) (N H : ℕ) : ℚ :=
  (A.card:ℚ)*(H:ℚ)/((N:ℚ)+H)

def windowVariance (A : Finset ℤ) (N H : ℕ) : ℚ :=
  ∑ t∈windowIndices N H,((windowCount A H t:ℚ)-windowMean A N H)^2

/-- Nonnegative square-error majorant for Cauchy on any subcollection
of endpoints. All terms are explicit finite cardinalities. -/
def windowErrorBudget (A : Finset ℤ) (N H : ℕ) : ℚ :=
  ((N:ℚ)+H)*((A.card*H+H*(H-1):ℕ):ℚ)-((A.card:ℚ)*H)^2

theorem windowVariance_scaled_identity {A : Finset ℤ} {N H : ℕ}
    (hbox : A⊆ markBox N) (hH : 0<H) :
    ((N:ℚ)+H)*windowVariance A N H=
      ((N:ℚ)+H)*(∑ t∈windowIndices N H,(windowCount A H t:ℚ)^2)-
        ((A.card:ℚ)*H)^2 := by
  let μ := windowMean A N H
  let W := windowIndices N H
  have hs : ∑ t∈W,(windowCount A H t:ℚ)=(A.card:ℚ)*H := by
    exact_mod_cast windowCount_sum (H:=H) hbox
  have he : windowVariance A N H=
      (∑ t∈W,(windowCount A H t:ℚ)^2)-2*μ*((A.card:ℚ)*H)+((N:ℚ)+H)*μ^2 := by
    calc
      _ = ∑ t∈W,((windowCount A H t:ℚ)^2-2*μ*(windowCount A H t:ℚ)+μ^2) := by
        apply sum_congr rfl
        intro t ht
        ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,←mul_sum,hs,sum_const,nsmul_eq_mul]
        change _ - _ + ((windowIndices N H).card:ℚ)*μ^2=_
        rw [windowIndices_card,Nat.cast_add]
  rw [he]
  unfold μ windowMean
  have hT : ((N:ℚ)+H)≠0 := by positivity
  field_simp [hT]
  ring

theorem windowVariance_scaled_bound {A : Finset ℤ} {N H : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H) :
    ((N:ℚ)+H)*windowVariance A N H≤ windowErrorBudget A N H := by
  rw [windowVariance_scaled_identity hbox hH]
  have hh := windowCount_second_moment (H:=H) hS hbox
  have hh' : ∑ t∈windowIndices N H,(windowCount A H t:ℚ)^2≤
      ((A.card*H+H*(H-1):ℕ):ℚ) := by exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_left hh' (by positivity : 0≤ (N:ℚ)+H)
  unfold windowErrorBudget
  linarith

/-- Uniform Cauchy bound on the excess count in any subset of window
endpoints. E is a rational square-root certificate, not an estimate
whose existence is assumed by the interval calculation. -/
theorem windowCount_subset_upper {A J : Finset ℤ} {N H : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H)
    (hJ : J⊆ windowIndices N H) (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2) :
    ∑ t∈J,(windowCount A H t:ℚ)≤ (J.card:ℚ)*windowMean A N H+E := by
  let f := fun t=>(windowCount A H t:ℚ)-windowMean A N H
  have hc := sum_mul_sq_le_sq_mul_sq J f (fun _=>(1:ℚ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul] at hc
  have hv : ∑ t∈J,f t^2≤ windowVariance A N H :=
    sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _=>sq_nonneg _)
  have hcard : (J.card:ℚ)≤ (N:ℚ)+H := by
    have hh := card_le_card hJ
    rw [windowIndices_card] at hh
    exact_mod_cast hh
  have hVnon : 0≤ windowVariance A N H := sum_nonneg fun _ _=>sq_nonneg _
  have hh := mul_le_mul hv hcard (by positivity : 0≤ (J.card:ℚ)) hVnon
  have hsq : (∑ t∈J,f t)^2≤ E^2 := by
    have h1 : (∑ t∈J,f t)^2≤ ((N:ℚ)+H)*windowVariance A N H := by
      nlinarith
    exact h1.trans ((windowVariance_scaled_bound hS hbox hH).trans hE2)
  have hsum : ∑ t∈J,f t≤ E := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (by linarith : 0<(∑ t∈J,f t)+E)
    nlinarith
  unfold f at hsum
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hsum
  linarith

def intervalPart (A : Finset ℤ) (l r : ℤ) : Finset ℤ :=
  A.filter fun a=>l≤ a ∧ a≤ r

/-- One-sided absolute mark-count error on every interval. -/
def intervalSlack (A : Finset ℤ) (N H : ℕ) (E : ℚ) : ℚ :=
  (A.card:ℚ)*(H:ℚ)/((N:ℚ)+1)+E/(H:ℚ)

private theorem intervalSlack_nonneg (A : Finset ℤ) (N H : ℕ) {E : ℚ} (hE : 0≤ E) :
    0≤ intervalSlack A N H E := by unfold intervalSlack; positivity

private theorem intervalPart_clip {A : Finset ℤ} {N : ℕ} (hbox : A⊆ markBox N) (l r : ℤ) :
    intervalPart A l r=A∩Icc (max l 0) (min r (N:ℤ)) := by
  ext x
  simp only [intervalPart,mem_filter,mem_inter,mem_Icc]
  constructor
  · rintro ⟨hx,hl,hr⟩
    obtain ⟨h0,hN⟩ := mem_Icc.mp (hbox hx)
    exact ⟨hx,by omega,by omega⟩
  · rintro ⟨hx,hl,hr⟩
    exact ⟨hx,by omega,by omega⟩

/-- Upper interval discrepancy on a clipped integer interval. The
boundary of length H is paid explicitly. -/
theorem interval_count_upper {A : Finset ℤ} {N H : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H)
    (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2) (l r : ℤ) :
    ((intervalPart A l r).card:ℚ)≤
      (A.card:ℚ)/((N:ℚ)+1)*(intervalPart (markBox N) l r).card+intervalSlack A N H E := by
  let L := max l 0
  let R := min r (N:ℤ)
  let I := Icc L R
  have hI : intervalPart A l r=A∩I := intervalPart_clip hbox l r
  have hB : intervalPart (markBox N) l r=I := by
    rw [intervalPart_clip (Subset.rfl : markBox N⊆ markBox N) l r]
    apply inter_eq_right.mpr
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_Icc.mp hx
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  rw [hI,hB]
  by_cases hLR : L≤ R
  · let J := Icc L (R+(H:ℤ)-1)
    have hJ : J⊆ windowIndices N H := by
      intro t ht
      obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨by unfold L at ht1; omega,by unfold R at ht2; omega⟩
    have hJcard : J.card≤ I.card+H := by
      unfold J I
      rw [Int.card_Icc,Int.card_Icc]
      omega
    have hcover : ∀ a∈A∩I,markWindow H a⊆ J := by
      intro a ha t ht
      obtain ⟨ha1,ha2⟩ := mem_Icc.mp (mem_inter.mp ha).2
      obtain ⟨ht1,ht2⟩ := mem_Icc.mp ht
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hsum := windowCount_sum_cover (A∩I) J H hcover
    have hmono : ∀ t∈J,windowCount (A∩I) H t≤ windowCount A H t := by
      intro t ht
      unfold windowCount activeMarks
      apply card_le_card
      intro a ha
      obtain ⟨ha,ht⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_inter.mp ha).1,ht⟩
    have hh := sum_le_sum hmono
    rw [hsum] at hh
    have hh' : ((A∩I).card:ℚ)*(H:ℚ)≤ ∑ t∈J,(windowCount A H t:ℚ) := by exact_mod_cast hh
    have hu := windowCount_subset_upper hS hbox hH hJ hE hE2
    have hmean : windowMean A N H≤ (A.card:ℚ)*(H:ℚ)/((N:ℚ)+1) := by
      unfold windowMean
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact_mod_cast (show N+1≤ N+H by omega)
    have hJcard' : (J.card:ℚ)≤ (I.card:ℚ)+H := by exact_mod_cast hJcard
    have hprod := mul_le_mul hJcard' hmean (by unfold windowMean; positivity)
      (by positivity : 0≤ (I.card:ℚ)+H)
    have hf : ((A∩I).card:ℚ)*(H:ℚ)≤
        ((I.card:ℚ)+H)*((A.card:ℚ)*(H:ℚ)/((N:ℚ)+1))+E := by linarith
    have hHpos : (0:ℚ)<H := by exact_mod_cast hH
    have hMne : ((N:ℚ)+1)≠0 := by positivity
    have hHne := ne_of_gt hHpos
    calc
      _ ≤ (((I.card:ℚ)+H)*((A.card:ℚ)*(H:ℚ)/((N:ℚ)+1))+E)/(H:ℚ) :=
        (le_div_iff₀ hHpos).mpr hf
      _ = _ := by
        unfold intervalSlack
        field_simp [hMne,hHne]
        ring
  · have he : I=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨h1,h2⟩ := mem_Icc.mp hx
      omega
    simp only [he,inter_empty,card_empty,Nat.cast_zero,mul_zero,zero_add]
    exact intervalSlack_nonneg A N H hE

private theorem interval_partition {B : Finset ℤ} {N : ℕ} (hbox : B⊆ markBox N)
    {l r : ℤ} (hlr : l≤ r) :
    (intervalPart B 0 (l-1)).card+(intervalPart B l r).card+
      (intervalPart B (r+1) (N:ℤ)).card=B.card := by
  let L := intervalPart B 0 (l-1)
  let I := intervalPart B l r
  let R := intervalPart B (r+1) (N:ℤ)
  have h1 : Disjoint L I := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    omega
  have h2 : Disjoint (L∪I) R := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hy' := (mem_filter.mp hy).2
    rcases mem_union.mp hx with hx|hx
    · have hx' := (mem_filter.mp hx).2
      omega
    · have hx' := (mem_filter.mp hx).2
      omega
  have he : L∪I∪R=B := by
    ext x
    simp only [L,I,R,intervalPart,mem_union,mem_filter]
    constructor
    · rintro ((⟨hx,_,_⟩|⟨hx,_,_⟩)|⟨hx,_,_⟩) <;> exact hx
    · intro hx
      obtain ⟨h0,hN⟩ := mem_Icc.mp (hbox hx)
      by_cases hl : x<l
      · exact Or.inl (Or.inl ⟨hx,h0,by omega⟩)
      · by_cases hr : r<x
        · exact Or.inr ⟨hx,by omega,hN⟩
        · exact Or.inl (Or.inr ⟨hx,by omega,by omega⟩)
  change L.card+I.card+R.card=B.card
  rw [←card_union_of_disjoint h1,←card_union_of_disjoint h2,he]

/-- Two-sided interval discrepancy: the lower bound follows by paying
the two complementary interval boundaries. -/
theorem interval_count_lower {A : Finset ℤ} {N H : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H)
    (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2) (l r : ℤ) :
    (A.card:ℚ)/((N:ℚ)+1)*(intervalPart (markBox N) l r).card-
      2*intervalSlack A N H E≤ ((intervalPart A l r).card:ℚ) := by
  by_cases hlr : l≤ r
  · have h1 := interval_count_upper hS hbox hH hE hE2 0 (l-1)
    have h2 := interval_count_upper hS hbox hH hE hE2 (r+1) (N:ℤ)
    have hA := interval_partition hbox hlr
    have hB := interval_partition (Subset.rfl : markBox N⊆ markBox N) hlr
    rw [markBox_card] at hB
    have hA' : ((intervalPart A 0 (l-1)).card:ℚ)+
        (intervalPart A l r).card+(intervalPart A (r+1) (N:ℤ)).card=A.card := by exact_mod_cast hA
    have hB' : ((intervalPart (markBox N) 0 (l-1)).card:ℚ)+
        (intervalPart (markBox N) l r).card+(intervalPart (markBox N) (r+1) (N:ℤ)).card=(N:ℚ)+1 := by
      exact_mod_cast hB
    have hmul := congrArg (fun x : ℚ=>(A.card:ℚ)/((N:ℚ)+1)*x) hB'
    have hMne : ((N:ℚ)+1)≠0 := by positivity
    have he : (A.card:ℚ)/((N:ℚ)+1)*((N:ℚ)+1)=A.card := by field_simp [hMne]
    change (A.card:ℚ)/((N:ℚ)+1)*
      (((intervalPart (markBox N) 0 (l-1)).card:ℚ)+
        (intervalPart (markBox N) l r).card+(intervalPart (markBox N) (r+1) (N:ℤ)).card)=
          (A.card:ℚ)/((N:ℚ)+1)*((N:ℚ)+1) at hmul
    rw [he] at hmul
    nlinarith
  · have he (B : Finset ℤ) : intervalPart B l r=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨_,h1,h2⟩ := mem_filter.mp hx
      omega
    rw [he (markBox N),he A]
    simp only [card_empty,Nat.cast_zero,mul_zero,zero_sub,neg_nonpos]
    exact mul_nonneg (by norm_num) (intervalSlack_nonneg A N H hE)

#print axioms windowVariance_scaled_identity
#print axioms windowVariance_scaled_bound
#print axioms windowCount_subset_upper
#print axioms interval_count_upper
#print axioms interval_count_lower

end SidonLagSplit
