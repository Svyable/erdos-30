/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationDensity

namespace SidonLagSplit
open Finset

def unitBins (K : ℕ) : Finset (ℕ×ℕ) :=
  ((range K) ×ˢ (range K)).filter fun ij= > ij.1+ij.2 < K

def binIndex (N K : ℕ) (p : ℤ) : ℕ := (K*p.natAbs-1)/(N:ℚ)

def binFiber (A : Finset ℤ) (N K i : ℕ) : Finset ℤ :=
  (unspentInterval A N).filter fun p= > binIndex N K p=i

private theorem binIndex_lt_scaled {N K : ℕ} {p : ℤ}
    (hK : 0 < K) (hp : 0 < p) :
    binIndex N K p*N < K*p.natAbs := by
  have hp' : 0 < p.natAbs := by omega
  have hprod := Nat.mul_pos hK hp'
  unfold binIndex
  exact (Nat.div_mul_le_self _ _).trans_lt (by omega)

private theorem binIndex_lt {N K : ℕ} {p : ℤ}
    (hK : 0 < K) (hp : 0 < p) (hpN : p ≤ (N:ℤ)) :
    binIndex N K p < K := by
  have hp' : p.natAbs ≤ N := by omega
  have hl := binIndex_lt_scaled hK hp (N:=N)
  have hm := Nat.mul_le_mul_left K hp'
  by_contra! h
  have hcontra := Nat.mul_le_mul_right N h
  omega

private theorem binIndex_pair_lt {N K : ℕ} {p q : ℤ}
    (hK : 0 < K) (hp : 0 < p) (hq : 0 < q) (hs : p+q ≤ (N:ℤ)) :
    binIndex N K p+binIndex N K q < K := by
  have hpq : p.natAbs+q.natAbs ≤ N := by omega
  have h1 := binIndex_lt_scaled hK hp (N:=N)
  have h2 := binIndex_lt_scaled hK hq (N:=N)
  have h3 := Nat.mul_le_mul_left K hpq
  by_contra! h
  have h4 := Nat.mul_le_mul_right N h
  rw [Nat.add_mul] at h4
  rw [Nat.mul_add] at h3
  omega

private def sumPairs (A : Finset ℤ) (N : ℕ) : Finset (ℤ×ℤ) :=
  ((unspentInterval A N) ×ˢ (unspentInterval A N)).filter fun pq= > pq.1+pq.2 ≤ (N:ℤ)

private theorem twice_sumAdmissible_le {A : Finset ℤ} {N : ℕ} :
    2*(sumAdmissible A N).card ≤ (sumPairs A N).card := by
  let G := sumAdmissible A N
  let f := fun pq : ℤ×ℤ= > (pq.2,pq.1)
  have hinj : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hdis : Disjoint G (G.image f) := by
    rw [Finset.disjoint_left]
    intro pq hpq hpq'
    obtain ⟨pq',h',he⟩ := mem_image.mp hpq'
    have hlt := (mem_filter.mp (mem_filter.mp hpq).1).2
    have hlt' := (mem_filter.mp (mem_filter.mp h').1).2
    change pq.1 < pq.2 at hlt
    change pq'.1 < pq'.2 at hlt'
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    change pq'.2=pq.1 at h1
    change pq'.1=pq.2 at h2
    omega
  have hsub : G∪G.image f⊆sumPairs A N := by
    intro pq hpq
    rcases mem_union.mp hpq with hpq|hpq
    · obtain ⟨hm,hs⟩ := mem_filter.mp hpq
      exact mem_filter.mpr ⟨(mem_filter.mp hm).1,hs⟩
    · obtain ⟨pq',hpq',rfl⟩ := mem_image.mp hpq
      obtain ⟨hm,hs⟩ := mem_filter.mp hpq'
      obtain ⟨hm,_⟩ := mem_filter.mp hm
      obtain ⟨hp,hq⟩ := mem_product.mp hm
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,by change pq'.2+pq'.1 ≤ _; omega⟩
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hdis,card_image_of_injective _ hinj] at hh
  change 2*G.card ≤ _
  omega

/-- Actual encoded fiber count transported into a triangular grid of
unspent lag bins. Unlike a full-square product bound, it pays only
bin pairs whose lower endpoints can sum below the diameter. -/
theorem globalFiberRecords_bin_tariff {A : Finset ℤ} {N K : ℕ}
    (hS : Sidon (fun m= > m∈A)) (hbox : ∀ a∈A,0 ≤ a ∧ a ≤ (N:ℤ)) (hK : 0 < K) :
    (globalFiberRecords A).card≤
      ∑ ij∈unitBins K,(binFiber A N K ij.1).card*(binFiber A N K ij.2).card := by
  let F := fun ij : ℕ×ℕ= > binFiber A N K ij.1 ×ˢ binFiber A N K ij.2
  have hsub : sumPairs A N⊆(unitBins K).biUnion F := by
    intro pq hpq
    obtain ⟨hm,hs⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    have hp' := mem_Icc.mp (mem_sdiff.mp hp).1
    have hq' := mem_Icc.mp (mem_sdiff.mp hq).1
    let ij := (binIndex N K pq.1,binIndex N K pq.2)
    have h1 := binIndex_lt hK (by omega : 0 < pq.1) hp'.2
    have h2 := binIndex_lt hK (by omega : 0 < pq.2) hq'.2
    have h3 := binIndex_pair_lt hK (by omega : 0 < pq.1) (by omega : 0 < pq.2) hs
    refine mem_biUnion.mpr ⟨ij,?_,?_⟩
    · exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr h1,mem_range.mpr h2⟩,h3⟩
    · exact mem_product.mpr ⟨mem_filter.mpr ⟨hp,rfl⟩,mem_filter.mpr ⟨hq,rfl⟩⟩
  have hdis : (unitBins K:Set (ℕ×ℕ)).PairwiseDisjoint F := by
    intro ij hi kl hk hne
    change Disjoint (F ij) (F kl)
    rw [Finset.disjoint_left]
    intro pq hpq hpq'
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hp',hq'⟩ := mem_product.mp hpq'
    have h1 := (mem_filter.mp hp).2
    have h2 := (mem_filter.mp hq).2
    have h1' := (mem_filter.mp hp').2
    have h2' := (mem_filter.mp hq').2
    exact hne (Prod.ext (h1.symm.trans h1') (h2.symm.trans h2'))
  have hh := card_le_card hsub
  rw [card_biUnion hdis] at hh
  simp only [F,card_product] at hh
  exact (globalFiberRecords_sum_bound hS hbox).trans (twice_sumAdmissible_le.trans hh)

private theorem sum_unitBins {β : Type*} [AddCommMonoid β] (K : ℕ)
    (f : ℕ→ℕ→β) :
    ∑ ij∈unitBins K,f ij.1 ij.2 =
      ∑ i∈range K,∑ j∈range (K-i),f i j := by
  classical
  unfold unitBins
  rw [sum_filter,sum_product]
  apply sum_congr rfl
  intro i hi
  rw [←sum_filter]
  have he : (range K).filter (fun j= > i+j < K)=range (K-i) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [he]

/-- Rational ideal bin mass for the unspent-density x dx. -/
def idealBin (K i : ℕ) : ℚ := (2*(i:ℚ)+1)/(2*(K:ℚ)^2)

private theorem idealBin_nonneg (K i : ℕ) : 0 ≤ idealBin K i := by
  unfold idealBin
  positivity

private theorem sum_idealBin (K r : ℕ) (hK : 0 < K) :
    ∑ i∈range r,idealBin K i=(r:ℚ)^2/(2*(K:ℚ)^2) := by
  have hK' : (K:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    unfold idealBin
    push_cast
    field_simp [hK']
    ring

private theorem weighted_prefix (K r : ℕ) :
    6*(∑ i∈range r,(2*(i:ℚ)+1)*((K:ℚ)-i)^2)=
      3*(r:ℚ)^2*((r:ℚ)-1)^2+
      (1-4*(K:ℚ))*(r:ℚ)*((r:ℚ)-1)*(2*(r:ℚ)-1)+
      (6*(K:ℚ)^2-6*(K:ℚ))*(r:ℚ)*((r:ℚ)-1)+6*(r:ℚ)*(K:ℚ)^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,mul_add,ih]
    push_cast
    ring

/-- Exact upper Riemann grid constant, including the boundary strip.
It approaches 1/24 and is not assumed to be the actual fiber density. -/
theorem triangular_ideal_sum (K : ℕ) (hK : 0 < K) :
    ∑ ij∈unitBins K,idealBin K ij.1*idealBin K ij.2 =
      ((K:ℚ)+1)*((K:ℚ)^2+K+1)/(24*(K:ℚ)^3) := by
  have hK' : (K:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
  rw [sum_unitBins K (fun i j= > idealBin K i*idealBin K j)]
  have hg : (∑ i∈range K,∑ j∈range (K-i),idealBin K i*idealBin K j)=
      (∑ i∈range K,(2*(i:ℚ)+1)*((K:ℚ)-i)^2)/(4*(K:ℚ)^4) := by
    rw [sum_div]
    apply sum_congr rfl
    intro i hi
    rw [←mul_sum,sum_idealBin K (K-i) hK]
    unfold idealBin
    rw [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hi))]
    field_simp [hK']
    ring
  rw [hg]
  have h := weighted_prefix K K
  field_simp [hK']
  nlinarith [h]

private theorem prefix_linear (K r : ℕ) :
    ∑ i∈range r,((K:ℚ)-i)=(r:ℚ)*K-(r:ℚ)*((r:ℚ)-1)/2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

private theorem unitBins_card_rat (K : ℕ) :
    ((unitBins K).card:ℚ)=(K:ℚ)*((K:ℚ)+1)/2 := by
  calc
    _ = ∑ ij∈unitBins K,(1:ℚ) := by simp
    _ = ∑ i∈range K,∑ j∈range (K-i),(1:ℚ) := sum_unitBins K (fun _ _= > (1:ℚ))
    _ = ∑ i∈range K,((K:ℚ)-i) := by
      apply sum_congr rfl
      intro i hi
      simp [Nat.cast_sub (Nat.le_of_lt (mem_range.mp hi))]
    _ = _ := by rw [prefix_linear]; ring

/-- Explicit finite-bin discrepancy budget. The scalar input m is any
nonnegative observed mass profile dominated by idealBin+δ. -/
theorem triangular_discrepancy_tariff (K : ℕ) (hK : 0 < K) (m : ℕ→ℚ) (δ : ℚ)
    (hδ : 0 ≤ δ) (hm : ∀ i < K,0 ≤ m i ∧ m i ≤ idealBin K i+δ) :
    ∑ ij∈unitBins K,m ij.1*m ij.2 ≤
      ((K:ℚ)+1)*((K:ℚ)^2+K+1)/(24*(K:ℚ)^3)+
        (K:ℚ)*δ+(K:ℚ)*((K:ℚ)+1)*δ^2/2 := by
  have hterm : ∀ ij∈unitBins K,m ij.1*m ij.2≤
      idealBin K ij.1*idealBin K ij.2+
        (δ*idealBin K ij.1+δ*idealBin K ij.2+δ^2) := by
    intro ij hij
    obtain ⟨hij,_⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    have h1 := hm _ (mem_range.mp hi)
    have h2 := hm _ (mem_range.mp hj)
    have hle := mul_le_mul h1.2 h2.2 h2.1 (by linarith [idealBin_nonneg K ij.1])
    nlinarith
  have hle := sum_le_sum hterm
  rw [sum_add_distrib,triangular_ideal_sum K hK] at hle
  have hs : unitBins K⊆(range K)×ˢ(range K) := filter_subset _ _
  have hnon : ∀ ij∈(range K)×ˢ(range K),ij∉unitBins K →
      0 ≤ δ*idealBin K ij.1+δ*idealBin K ij.2 := by
    intro ij _ _
    exact add_nonneg (mul_nonneg hδ (idealBin_nonneg K ij.1))
      (mul_nonneg hδ (idealBin_nonneg K ij.2))
  have hrest := sum_le_sum_of_subset_of_nonneg hs hnon
  have hK' : (K:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
  have hsum : ∑ i∈range K,idealBin K i=(1/2:ℚ) := by
    rw [sum_idealBin K K hK]
    field_simp [hK']
  have he1 : (∑ ij∈(range K)×ˢ(range K),δ*idealBin K ij.1)=(K:ℚ)*δ/2 := by
    rw [sum_product]
    simp only [sum_const,card_range,nsmul_eq_mul,←mul_assoc,←mul_sum,hsum]
    ring
  have he2 : (∑ ij∈(range K)×ˢ(range K),δ*idealBin K ij.2)=(K:ℚ)*δ/2 := by
    rw [sum_product]
    simp only [←mul_sum,hsum,sum_const,card_range,nsmul_eq_mul]
    ring
  have he :
      ∑ ij∈(range K)×ˢ(range K),
        (δ*idealBin K ij.1+δ*idealBin K ij.2)=(K:ℚ)*δ := by
    rw [sum_add_distrib,he1,he2]
    ring
  rw [he] at hrest
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,unitBins_card_rat] at hle
  nlinarith

/-- Quantitative normalized fiber bound from actual bin counts. The
classical dense-Sidon equidistribution bridge is a separate input;
this statement does not assume the limiting estimate. -/
theorem globalFiberRecords_normalized_bins {A : Finset ℤ} {N K : ℕ}
    (hS : Sidon (fun m= > m∈A)) (hbox : ∀ a∈A,0 ≤ a ∧ a ≤ (N:ℤ))
    (hN : 0 < N) (hK : 0 < K) (δ : ℚ) (hδ : 0 ≤ δ)
    (hm : ∀ i < K,((binFiber A N K i).card:ℚ)/(N:ℚ) ≤ idealBin K i+δ) :
    ((globalFiberRecords A).card:ℚ)/(N:ℚ)^2 ≤
      ((K:ℚ)+1)*((K:ℚ)^2+K+1)/(24*(K:ℚ)^3)+
        (K:ℚ)*δ+(K:ℚ)*((K:ℚ)+1)*δ^2/2 := by
  let m := fun i= > ((binFiber A N K i).card:ℚ)/(N:ℚ)
  have h := triangular_discrepancy_tariff K hK m δ hδ
    (fun i hi= > ⟨by unfold m; positivity,hm i hi⟩)
  have hf := globalFiberRecords_bin_tariff hS hbox hK
  have hf' : ((globalFiberRecords A).card:ℚ)≤
      ∑ ij∈unitBins K,((binFiber A N K ij.1).card:ℚ)*(binFiber A N K ij.2).card := by
    exact_mod_cast hf
  have hN' : (N:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hNpos : 0 < (N:ℚ)^2 := by positivity
  have hh := div_le_div_of_nonneg_right hf' hNpos.le
  rw [sum_div] at hh
  have he : (∑ ij∈unitBins K,
      ((binFiber A N K ij.1).card:ℚ)*(binFiber A N K ij.2).card/(N:ℚ)^2)=
      ∑ ij∈unitBins K,m ij.1*m ij.2 := by
    apply sum_congr rfl
    intro ij hi
    unfold m
    field_simp [hN']
  rw [he] at hh
  exact hh.trans h

#print axioms globalFiberRecords_bin_tariff
#print axioms triangular_ideal_sum
#print axioms triangular_discrepancy_tariff
#print axioms globalFiberRecords_normalized_bins

end SidonLagSplit
