/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationDiscrepancy

namespace SidonLagSplit
open Finset

/-- The positive-difference population on a given integer interval is
exactly the corresponding actual ordered owner count. -/
theorem difference_interval_count {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {l r : ℤ} (hl : 1≤ l) :
    (reverseDifferences A∩Icc l r).card=
      ∑ b∈A,(intervalPart A (b+l) (b+r)).card := by
  let F := (sortedPairs A).filter fun uv=>diffOf uv∈Icc l r
  have he : F.image diffOf=reverseDifferences A∩Icc l r := by
    rw [reverseDifferences_eq_image]
    ext d
    constructor
    · intro hd
      obtain ⟨uv,huv,rfl⟩ := mem_image.mp hd
      obtain ⟨huv,hd⟩ := mem_filter.mp huv
      exact mem_inter.mpr ⟨mem_image.mpr ⟨uv,huv,rfl⟩,hd⟩
    · intro hd
      obtain ⟨hd,hI⟩ := mem_inter.mp hd
      obtain ⟨uv,huv,rfl⟩ := mem_image.mp hd
      exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨huv,hI⟩,rfl⟩
  have hinj : Set.InjOn diffOf (F:Set (ℤ×ℤ)) :=
    fun uv huv ce hce hh=>diffOf_inj hS (mem_filter.mp huv).1 (mem_filter.mp hce).1 hh
  rw [←he,card_image_iff.mpr hinj]
  let G := fun b : ℤ=>(intervalPart A (b+l) (b+r)).image fun a=>(b,a)
  have hG : A.biUnion G=F := by
    ext uv
    constructor
    · intro huv
      obtain ⟨b,hb,huv⟩ := mem_biUnion.mp huv
      obtain ⟨a,ha,rfl⟩ := mem_image.mp huv
      obtain ⟨ha,hlo,hhi⟩ := mem_filter.mp ha
      have hlt : b<a := by omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hb,ha⟩,hlt⟩,
        mem_Icc.mpr ⟨by change l≤ a-b; omega,by change a-b≤ r; omega⟩⟩
    · rintro huv
      obtain ⟨hm,hd⟩ := mem_filter.mp huv
      obtain ⟨hm,_⟩ := mem_filter.mp hm
      obtain ⟨hb,ha⟩ := mem_product.mp hm
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
      change l≤ uv.2-uv.1 at hlo
      change uv.2-uv.1≤ r at hhi
      refine mem_biUnion.mpr ⟨uv.1,hb,mem_image.mpr ⟨uv.2,?_,rfl⟩⟩
      exact mem_filter.mpr ⟨ha,by omega,by omega⟩
  have hdis : (A:Set ℤ).PairwiseDisjoint G := by
    intro b hb c hc hne
    change Disjoint (G b) (G c)
    rw [Finset.disjoint_left]
    intro uv huv huv'
    obtain ⟨_,_,rfl⟩ := mem_image.mp huv
    obtain ⟨_,_,he⟩ := mem_image.mp huv'
    exact hne (congrArg Prod.fst he).symm
  rw [←hG,card_biUnion hdis]
  apply sum_congr rfl
  intro b hb
  exact card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)

private theorem translated_box_count {N : ℕ} {b l r : ℤ} (hb : b∈markBox N) (hl : 1≤ l) :
    (intervalPart (markBox N) (b+l) (b+r)).card=
      ((Icc l r).filter fun d=>b≤ (N:ℤ)-d).card := by
  let F := (Icc l r).filter fun d=>b≤ (N:ℤ)-d
  let f := fun d : ℤ=>b+d
  have h0 := (mem_Icc.mp hb).1
  have he : F.image f=intervalPart (markBox N) (b+l) (b+r) := by
    ext a
    constructor
    · intro ha
      obtain ⟨d,hd,rfl⟩ := mem_image.mp ha
      obtain ⟨hd,hbd⟩ := mem_filter.mp hd
      obtain ⟨hdl,hdr⟩ := mem_Icc.mp hd
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by unfold f; omega,by unfold f; omega⟩,
        by unfold f; omega,by unfold f; omega⟩
    · intro ha
      obtain ⟨ha,hlo,hhi⟩ := mem_filter.mp ha
      obtain ⟨ha0,haN⟩ := mem_Icc.mp ha
      exact mem_image.mpr ⟨a-b,mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩,by unfold f; omega⟩
  rw [←he,card_image_of_injective _ (fun _ _ h=>by unfold f at h; omega)]

/-- Fubini through all feasible positive differences: box counts around
old marks turn into actual mark prefix populations. -/
theorem translated_box_count_sum {A : Finset ℤ} {N : ℕ} (hbox : A⊆ markBox N)
    {l r : ℤ} (hl : 1≤ l) :
    ∑ b∈A,(intervalPart (markBox N) (b+l) (b+r)).card=
      ∑ d∈Icc l r,(intervalPart A 0 ((N:ℤ)-d)).card := by
  calc
    _ = ∑ b∈A,∑ d∈Icc l r,if b≤ (N:ℤ)-d then 1 else 0 := by
      apply sum_congr rfl
      intro b hb
      rw [translated_box_count (hbox hb) hl,filter_card_sum_ones]
    _ = ∑ d∈Icc l r,∑ b∈A,if b≤ (N:ℤ)-d then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      rw [←filter_card_sum_ones]
      have he : A.filter (fun b=>b≤ (N:ℤ)-d)=intervalPart A 0 ((N:ℤ)-d) := by
        ext b
        simp only [intervalPart,mem_filter]
        constructor
        · rintro ⟨hb,h⟩
          exact ⟨hb,(mem_Icc.mp (hbox hb)).1,h⟩
        · rintro ⟨hb,_,h⟩
          exact ⟨hb,h⟩
      rw [he]

private theorem prefix_box_card_rat {N : ℕ} {d : ℤ} (hd : 0≤ d) (hdN : d≤ (N:ℤ)) :
    ((intervalPart (markBox N) 0 ((N:ℤ)-d)).card:ℚ)=(N:ℚ)+1-(d:ℚ) := by
  have he : intervalPart (markBox N) 0 ((N:ℤ)-d)=Icc 0 ((N:ℤ)-d) := by
    ext x
    simp only [intervalPart,markBox,mem_filter,mem_Icc]
    constructor
    · exact fun h=>h.2
    · intro h
      exact ⟨⟨h.1,by omega⟩,h⟩
  rw [he,Int.card_Icc]
  have hnon : 0≤ (N:ℤ)-d+1-0 := by omega
  have hcast := Int.toNat_of_nonneg hnon
  exact_mod_cast (show ((↑(((N:ℤ)-d+1-0).toNat)):ℤ)=(N:ℤ)+1-d by omega)

/-- Fully discrete difference distribution, no measure or limit
machinery. Pay the interval error once for translates and once for
their prefix populations. -/
theorem difference_interval_lower {A : Finset ℤ} {N H : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H)
    (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2)
    {l r : ℤ} (hl : 1≤ l) (hr : r≤ (N:ℤ)) :
    ((A.card:ℚ)/((N:ℚ)+1))^2*(∑ d∈Icc l r,((N:ℚ)+1-(d:ℚ)))-
      4*(A.card:ℚ)*intervalSlack A N H E≤
        ((reverseDifferences A∩Icc l r).card:ℚ) := by
  let J := Icc l r
  let a := (A.card:ℚ)/((N:ℚ)+1)
  let S := intervalSlack A N H E
  have ha : 0≤ a := by unfold a; positivity
  have hS0 : 0≤ S := by unfold S intervalSlack; positivity
  have h1 : ∀ b∈A,
      a*(intervalPart (markBox N) (b+l) (b+r)).card-2*S≤
        ((intervalPart A (b+l) (b+r)).card:ℚ) := fun b hb=>
          interval_count_lower hS hbox hH hE hE2 (b+l) (b+r)
  have hsum1 := sum_le_sum h1
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum1
  have hcount : ((reverseDifferences A∩J).card:ℚ)=
      ∑ b∈A,((intervalPart A (b+l) (b+r)).card:ℚ) := by
    exact_mod_cast difference_interval_count hS hl (r:=r)
  rw [←hcount] at hsum1
  have hfub : (∑ b∈A,((intervalPart (markBox N) (b+l) (b+r)).card:ℚ))=
      ∑ d∈J,((intervalPart A 0 ((N:ℤ)-d)).card:ℚ) := by
    exact_mod_cast translated_box_count_sum hbox hl (r:=r)
  rw [hfub] at hsum1
  have h2 : ∀ d∈J,
      a*((N:ℚ)+1-(d:ℚ))-2*S≤ ((intervalPart A 0 ((N:ℤ)-d)).card:ℚ) := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    have hh := interval_count_lower hS hbox hH hE hE2 0 ((N:ℤ)-d)
    rw [prefix_box_card_rat (by omega : 0≤ d) (by omega : d≤ (N:ℤ))] at hh
    exact hh
  have hsum2 := sum_le_sum h2
  rw [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul] at hsum2
  have hJsub : J⊆ markBox N := by
    intro d hd
    obtain ⟨hd1,hd2⟩ := mem_Icc.mp hd
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have hJcard : (J.card:ℚ)≤ (N:ℚ)+1 := by
    have hh := card_le_card hJsub
    rw [markBox_card] at hh
    exact_mod_cast hh
  have hJprod := mul_le_mul_of_nonneg_left hJcard ha
  have hane : ((N:ℚ)+1)≠0 := by positivity
  have hae : a*((N:ℚ)+1)=A.card := by unfold a; field_simp [hane]
  rw [hae] at hJprod
  have hmul2 := mul_le_mul_of_nonneg_left hsum2 ha
  have hmul3 := mul_le_mul_of_nonneg_right hJprod hS0
  change a^2*(∑ d∈J,((N:ℚ)+1-(d:ℚ)))-4*(A.card:ℚ)*S≤
    ((reverseDifferences A∩J).card:ℚ)
  nlinarith

private theorem unspent_interval_card_eq {A : Finset ℤ} {l r : ℤ} :
    (Icc l r \ reverseDifferences A).card=
      (Icc l r).card-(reverseDifferences A∩Icc l r).card := by
  have he : Icc l r \ reverseDifferences A =
      Icc l r \ (reverseDifferences A∩Icc l r) := by
    ext d
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [he,card_sdiff_of_subset inter_subset_right]

/-- Unspent mass in any integer lag interval, relative to the discrete
ideal d/(N+1), with the full error retained. -/
theorem unspent_interval_discrepancy {A : Finset ℤ} {N H : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hH : 0<H)
    (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2)
    {l r : ℤ} (hl : 1≤ l) (hr : r≤ (N:ℤ)) :
    ((Icc l r \ reverseDifferences A).card:ℚ)≤
      (∑ d∈Icc l r,(d:ℚ)/((N:ℚ)+1))+
      (N:ℚ)*|1-(A.card:ℚ)^2/((N:ℚ)+1)|+4*(A.card:ℚ)*intervalSlack A N H E := by
  let J := Icc l r
  let M : ℚ := (N:ℚ)+1
  let Z := ∑ d∈J,(M-(d:ℚ))
  have hM : 0<M := by unfold M; positivity
  have hd := difference_interval_lower hS hbox hH hE hE2 hl hr
  have he := unspent_interval_card_eq (A:=A) (l:=l) (r:=r)
  have hsub : reverseDifferences A∩J⊆ J := inter_subset_right
  have hcard := card_le_card hsub
  have he' : ((J \ reverseDifferences A).card:ℚ)=
      (J.card:ℚ)-(reverseDifferences A∩J).card := by
    rw [he,Nat.cast_sub hcard]
  have hZ : 0≤ Z := by
    apply sum_nonneg
    intro d hd
    have hdN := (mem_Icc.mp hd).2.trans hr
    unfold M
    exact_mod_cast (show 0≤ (N:ℤ)+1-d by omega)
  have hZmax : Z≤ M*N := by
    have hs : J⊆ Icc 1 (N:ℤ) := by
      intro d hd
      obtain ⟨h1,h2⟩ := mem_Icc.mp hd
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have hc := card_le_card hs
    have hI : (Icc 1 (N:ℤ)).card=N := by
      rw [Int.card_Icc]
      have hh : (N:ℤ)+1-1=(N:ℤ) := by omega
      exact congrArg Int.toNat hh
    rw [hI] at hc
    have hsum : Z≤ ∑ _d∈J,M := by
      apply sum_le_sum
      intro d hd
      have hpos := (mem_Icc.mp hd).1
      have hd0 : 0≤ (d:ℚ) := by exact_mod_cast (show 0≤ d by omega)
      linarith
    rw [sum_const,nsmul_eq_mul] at hsum
    exact hsum.trans (by
      have hc' : (J.card:ℚ)≤ N := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_right hc' hM.le])
  have hZ0 : 0≤ Z/M := div_nonneg hZ hM.le
  have hZ1 : Z/M≤ N := (div_le_iff₀ hM).mpr (by nlinarith)
  have hdecomp : (J.card:ℚ)-(A.card:ℚ)^2/M^2*Z=
      (∑ d∈J,(d:ℚ)/M)+(1-(A.card:ℚ)^2/M)*(Z/M) := by
    have hsum : Z=(J.card:ℚ)*M-∑ d∈J,(d:ℚ) := by
      unfold Z
      rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [hsum,←sum_div]
    field_simp [ne_of_gt hM]
    ring
  have habs : (1-(A.card:ℚ)^2/M)*(Z/M)≤ (N:ℚ)*|1-(A.card:ℚ)^2/M| := by
    have hh := mul_le_mul (le_abs_self (1-(A.card:ℚ)^2/M)) hZ1 hZ0 (abs_nonneg _)
    nlinarith
  change ((J \ reverseDifferences A).card:ℚ)≤
    (∑ d∈J,(d:ℚ)/M)+(N:ℚ)*|1-(A.card:ℚ)^2/M|+4*(A.card:ℚ)*intervalSlack A N H E
  rw [he']
  change ((A.card:ℚ)/M)^2*Z-4*(A.card:ℚ)*intervalSlack A N H E≤
    ((reverseDifferences A∩J).card:ℚ) at hd
  rw [div_pow] at hd
  linarith

#print axioms difference_interval_count
#print axioms translated_box_count_sum
#print axioms difference_interval_lower
#print axioms unspent_interval_discrepancy

end SidonLagSplit
