/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationLedger

namespace SidonLagSplit
open Finset

def sortedPairs (A : Finset ℤ) : Finset (ℤ×ℤ) :=
  (A ×ˢ A).filter fun uv=>uv.1<uv.2

private theorem sortedPairs_card (A : Finset ℤ) :
    (sortedPairs A).card=A.card.choose 2 := by
  let f := fun uv : ℤ×ℤ=>({uv.1,uv.2}:Finset ℤ)
  have hEq : (sortedPairs A).image f=A.powersetCard 2 := by
    ext T
    constructor
    · intro hT
      obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hT
      obtain ⟨hm,hlt⟩ := mem_filter.mp huv
      obtain ⟨hu,hv⟩ := mem_product.mp hm
      change u<v at hlt
      apply mem_powersetCard.mpr
      change ({u,v}:Finset ℤ)⊆A ∧ ({u,v}:Finset ℤ).card=2
      refine ⟨?_,by simp [ne_of_lt hlt]⟩
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact hu
      · exact hv
    · intro hT
      obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hT
      obtain ⟨u,v,huv,rfl⟩ := card_eq_two.mp hc
      have hu := hsub (by simp : u∈({u,v}:Finset ℤ))
      have hv := hsub (by simp : v∈({u,v}:Finset ℤ))
      by_cases hlt : u<v
      · exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hlt⟩,rfl⟩
      · have hgt : v<u := by omega
        refine mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,hgt⟩,?_⟩
        change ({v,u}:Finset ℤ)={u,v}
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
  have hinj : Set.InjOn f (sortedPairs A:Set (ℤ×ℤ)) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    have h1 := (mem_filter.mp hab).2
    have h2 := (mem_filter.mp hcd).2
    change a<b at h1
    change c<d at h2
    change ({a,b}:Finset ℤ)={c,d} at he
    have ha : a∈({c,d}:Finset ℤ) := by rw [←he]; simp
    have hb : b∈({c,d}:Finset ℤ) := by rw [←he]; simp
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with ha|ha <;> rcases hb with hb|hb <;>
      exact Prod.ext (by omega) (by omega)
  rw [← card_powersetCard,← hEq,card_image_iff.mpr hinj]

private def diffOf (uv : ℤ×ℤ) : ℤ := uv.2-uv.1

/-- Sorted owner pairs are recovered from their positive differences. -/
private theorem diffOf_inj {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    Set.InjOn diffOf (sortedPairs A:Set (ℤ×ℤ)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨hm,hlt⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  obtain ⟨hm',hlt'⟩ := mem_filter.mp hcd
  obtain ⟨hc,hd⟩ := mem_product.mp hm'
  change a<b at hlt
  change c<d at hlt'
  change b-a=d-c at he
  rcases hS b c d a hb hc hd ha (by omega) with h|h
  · exact Prod.ext h.2.symm h.1
  · omega

private theorem reverseDifferences_eq_image (A : Finset ℤ) :
    reverseDifferences A=(sortedPairs A).image diffOf := by
  ext d
  constructor
  · intro h
    obtain ⟨⟨v,u⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨hm,hlt⟩ := mem_filter.mp hm
    obtain ⟨hv,hu⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,hlt⟩,he⟩
  · intro h
    obtain ⟨⟨u,v⟩,hm,he⟩ := mem_image.mp h
    obtain ⟨hm,hlt⟩ := mem_filter.mp hm
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    exact mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨mem_product.mpr ⟨hv,hu⟩,hlt⟩,he⟩

private theorem reverseDifferences_card {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    (reverseDifferences A).card=A.card.choose 2 := by
  rw [reverseDifferences_eq_image,card_image_iff.mpr (diffOf_inj hS),sortedPairs_card]

def unspentInterval (A : Finset ℤ) (N : ℕ) : Finset ℤ :=
  Icc 1 (N:ℤ) \ reverseDifferences A

def shortUnspent (A : Finset ℤ) (N : ℕ) : Finset ℤ :=
  (unspentInterval A N).filter fun p=>2*p≤(N:ℤ)

def longUnspent (A : Finset ℤ) (N : ℕ) : Finset ℤ :=
  (unspentInterval A N).filter fun p=>(N:ℤ)<2*p

def sumAdmissible (A : Finset ℤ) (N : ℕ) : Finset (ℤ×ℤ) :=
  (sortedPairs (unspentInterval A N)).filter fun pq=>pq.1+pq.2≤(N:ℤ)

/-- Each record is one actual saturated center on a specified old
positive-difference owner, represented by its complementary owner pair. -/
def globalFiberRecords (A : Finset ℤ) : Finset ((ℤ×ℤ)×(ℤ×ℤ)) :=
  (sortedPairs A).biUnion fun uv=>
    (admissiblePairs A uv.1 uv.2 (uv.2-uv.1)).image fun ce=>(uv,ce)

theorem globalFiberRecords_eq_sum {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    (globalFiberRecords A).card =
      ∑ uv∈sortedPairs A,(unspentSaturatedCenters A uv.1 uv.2 (uv.2-uv.1)).card := by
  classical
  let f := fun uv : ℤ×ℤ=>(admissiblePairs A uv.1 uv.2 (uv.2-uv.1)).image fun ce=>(uv,ce)
  have hdis : (sortedPairs A:Set (ℤ×ℤ)).PairwiseDisjoint f := by
    intro u hu v hv hne
    change Disjoint (f u) (f v)
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨_,_,rfl⟩ := mem_image.mp hx
    obtain ⟨_,_,he⟩ := mem_image.mp hx'
    exact hne (congrArg Prod.fst he).symm
  change ((sortedPairs A).biUnion f).card=_
  rw [card_biUnion hdis]
  apply sum_congr rfl
  intro uv huv
  have hinj : Function.Injective (fun ce : ℤ×ℤ=>(uv,ce)) := fun _ _ h=>congrArg Prod.snd h
  change ((admissiblePairs A uv.1 uv.2 (uv.2-uv.1)).image _).card=_
  rw [card_image_of_injective _ hinj,unspentSaturatedCenters_card hS]

private def recordD (r : (ℤ×ℤ)×(ℤ×ℤ)) : ℤ := diffOf r.1
private def recordH (r : (ℤ×ℤ)×(ℤ×ℤ)) : ℤ := diffOf r.2
private def recordP (r : (ℤ×ℤ)×(ℤ×ℤ)) : ℤ := (recordD r+recordH r)/2
private def recordQ (r : (ℤ×ℤ)×(ℤ×ℤ)) : ℤ :=
  (max (recordD r) (recordH r)-min (recordD r) (recordH r))/2
private def recordEncoding (r : (ℤ×ℤ)×(ℤ×ℤ)) : (ℤ×ℤ)×Bool :=
  ((recordQ r,recordP r),decide (recordD r<recordH r))

private theorem record_input {A : Finset ℤ} {r : (ℤ×ℤ)×(ℤ×ℤ)}
    (hr : r∈globalFiberRecords A) :
    r.1∈sortedPairs A ∧ r.2∈admissiblePairs A r.1.1 r.1.2 (r.1.2-r.1.1) := by
  obtain ⟨uv,huv,hr'⟩ := mem_biUnion.mp hr
  obtain ⟨ce,hce,rfl⟩ := mem_image.mp hr'
  exact ⟨huv,hce⟩

private theorem record_data {A : Finset ℤ} {r : (ℤ×ℤ)×(ℤ×ℤ)}
    (hS : Sidon (fun m=>m∈A)) (hr : r∈globalFiberRecords A) :
    r.2∈sortedPairs A ∧ 0<recordD r ∧ 0<recordH r ∧
      recordD r≠recordH r ∧ (recordD r+recordH r)%2=0 ∧
      recordP r∉reverseDifferences A ∧ recordQ r∉reverseDifferences A := by
  rcases r with ⟨⟨u,v⟩,⟨c,e⟩⟩
  obtain ⟨huv,hce⟩ := record_input hr
  obtain ⟨hm,hlt⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  obtain ⟨hce,hlags⟩ := mem_filter.mp hce
  obtain ⟨hc,he,hcu,hcv,heu,hev,hce',hpar⟩ := mem_translationPairs.mp hce
  change u<v at hlt
  change c<e at hce'
  change (c+e-(v-u))%2=0 at hpar
  have hceS : (c,e)∈sortedPairs A := mem_filter.mpr ⟨mem_product.mpr ⟨hc,he⟩,hce'⟩
  have hDne : v-u≠e-c := by
    intro heq
    have h := diffOf_inj hS huv hceS heq
    exact hcu (congrArg Prod.fst h).symm
  have hpar' : (v-u+(e-c))%2=0 := by omega
  let y := centerOf (v-u) (c,e)
  have hy : 2*y=c+e-(v-u) := by
    unfold y centerOf
    change 2*((c+e-(v-u))/2)=c+e-(v-u)
    omega
  have hp0 : ((e-y).natAbs:ℤ)∉reverseDifferences A :=
    hlags _ (by simp [candidateLags,y])
  have hq0 : ((c-y).natAbs:ℤ)∉reverseDifferences A :=
    hlags _ (by simp [candidateLags,y])
  have hpe : e-y=(v-u+(e-c))/2 := by omega
  have hpeq : ((e-y).natAbs:ℤ)=(v-u+(e-c))/2 := by
    have hs : Signed (e-y) ((e-y).natAbs:ℤ) := Int.natAbs_eq_iff.mp rfl
    have hn : 0≤((e-y).natAbs:ℤ) := by positivity
    rcases hs with hs|hs <;> omega
  have hqeq : ((c-y).natAbs:ℤ)=(max (v-u) (e-c)-min (v-u) (e-c))/2 := by
    have hs : Signed (c-y) ((c-y).natAbs:ℤ) := Int.natAbs_eq_iff.mp rfl
    have hn : 0≤((c-y).natAbs:ℤ) := by positivity
    rcases hs with hs|hs <;> omega
  refine ⟨hceS,by change 0<v-u; omega,by change 0<e-c; omega,
    hDne,hpar',?_,?_⟩
  · change (v-u+(e-c))/2∉reverseDifferences A
    rw [←hpeq]
    exact hp0
  · change (max (v-u) (e-c)-min (v-u) (e-c))/2∉reverseDifferences A
    rw [←hqeq]
    exact hq0

private theorem recordEncoding_inj {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    Set.InjOn recordEncoding (globalFiberRecords A:Set ((ℤ×ℤ)×(ℤ×ℤ))) := by
  intro r hr r' hr' he
  obtain ⟨hu, _⟩ := record_input hr
  obtain ⟨hu', _⟩ := record_input hr'
  obtain ⟨hc,hd,hh,hne,hpar,_,_⟩ := record_data hS hr
  obtain ⟨hc',hd',hh',hne',hpar',_,_⟩ := record_data hS hr'
  have h1 := congrArg (fun x : (ℤ×ℤ)×Bool=>x.1.1) he
  have h2 := congrArg (fun x : (ℤ×ℤ)×Bool=>x.1.2) he
  have h3 := congrArg Prod.snd he
  change recordQ r=recordQ r' at h1
  change recordP r=recordP r' at h2
  change decide (recordD r<recordH r)=decide (recordD r'<recordH r') at h3
  unfold recordP at h2
  unfold recordQ at h1
  have hD : recordD r=recordD r' := by
    by_cases hlt : recordD r<recordH r <;> by_cases hlt' : recordD r'<recordH r'
    · rw [max_eq_right hlt.le,min_eq_left hlt.le,max_eq_right hlt'.le,min_eq_left hlt'.le] at h1
      omega
    · simp [hlt,hlt'] at h3
    · simp [hlt,hlt'] at h3
    · have hge : recordH r≤recordD r := by omega
      have hge' : recordH r'≤recordD r' := by omega
      rw [max_eq_left hge,min_eq_right hge,max_eq_left hge',min_eq_right hge'] at h1
      omega
  have hH : recordH r=recordH r' := by omega
  exact Prod.ext (diffOf_inj hS hu hu' hD) (diffOf_inj hS hc hc' hH)

/-- Diameter is load-bearing: both induced unspent lags lie in [1,N]
and their sum cannot exceed N. The orientation bit is the only
remaining ambiguity. -/
theorem globalFiberRecords_sum_bound {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    (globalFiberRecords A).card≤2*(sumAdmissible A N).card := by
  have hsub : (globalFiberRecords A).image recordEncoding⊆
      sumAdmissible A N ×ˢ (univ:Finset Bool) := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hx
    obtain ⟨huv,_⟩ := record_input hr
    obtain ⟨hce,hd,hh,hne,hpar,hp,hq⟩ := record_data hS hr
    obtain ⟨hm,_⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    obtain ⟨hm',_⟩ := mem_filter.mp hce
    obtain ⟨hc,he⟩ := mem_product.mp hm'
    have hdN : recordD r≤(N:ℤ) := by
      unfold recordD diffOf
      have h1 := hbox _ hu
      have h2 := hbox _ hv
      omega
    have hhN : recordH r≤(N:ℤ) := by
      unfold recordH diffOf
      have h1 := hbox _ hc
      have h2 := hbox _ he
      omega
    have hQP : 0<recordQ r ∧ recordQ r<recordP r ∧ recordQ r+recordP r≤(N:ℤ) := by
      unfold recordQ recordP
      omega
    have hqu : recordQ r∈unspentInterval A N :=
      mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hq⟩
    have hpu : recordP r∈unspentInterval A N :=
      mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp⟩
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_product.mpr ⟨hqu,hpu⟩,hQP.2.1⟩,hQP.2.2⟩,mem_univ _⟩
  have hh := card_le_card hsub
  rw [card_image_iff.mpr (recordEncoding_inj hS),card_product] at hh
  simp at hh
  omega

private theorem sortedPairs_mono {A B : Finset ℤ} (h : A⊆B) :
    sortedPairs A⊆sortedPairs B := by
  intro x hx
  obtain ⟨hm,hl⟩ := mem_filter.mp hx
  obtain ⟨ha,hb⟩ := mem_product.mp hm
  exact mem_filter.mpr ⟨mem_product.mpr ⟨h ha,h hb⟩,hl⟩

/-- No two long unspent lags can occur together in the encoded pair,
because their sum would exceed the diameter. -/
theorem globalFiberRecords_short_tariff {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    (globalFiberRecords A).card≤2*((unspentInterval A N).card.choose 2-
      (longUnspent A N).card.choose 2) := by
  have hsub : sortedPairs (longUnspent A N)⊆sortedPairs (unspentInterval A N) :=
    sortedPairs_mono (filter_subset _ _)
  have hgood : sumAdmissible A N⊆sortedPairs (unspentInterval A N) \ sortedPairs (longUnspent A N) := by
    intro pq hpq
    obtain ⟨hm,hsum⟩ := mem_filter.mp hpq
    refine mem_sdiff.mpr ⟨hm,?_⟩
    intro hl
    obtain ⟨hl,_⟩ := mem_filter.mp hl
    obtain ⟨hp,hq⟩ := mem_product.mp hl
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega
  have hh := card_le_card hgood
  rw [card_sdiff_of_subset hsub,sortedPairs_card,sortedPairs_card] at hh
  have hF := globalFiberRecords_sum_bound hS hbox
  omega

#print axioms globalFiberRecords_eq_sum
#print axioms globalFiberRecords_sum_bound
#print axioms globalFiberRecords_short_tariff

def lowerHalf (A : Finset ℤ) (N : ℕ) : Finset ℤ :=
  A.filter fun a=>2*a≤(N:ℤ)

def upperHalf (A : Finset ℤ) (N : ℕ) : Finset ℤ :=
  A.filter fun a=>(N:ℤ)<2*a

private theorem diff_short_cover {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    (lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2≤
      ((Icc 1 ((N/2:ℕ):ℤ))∩reverseDifferences A).card := by
  let L := sortedPairs (lowerHalf A N)
  let H := sortedPairs (upperHalf A N)
  have hdis : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro x hL hH
    obtain ⟨hL,_⟩ := mem_filter.mp hL
    obtain ⟨hH,_⟩ := mem_filter.mp hH
    obtain ⟨ha,_⟩ := mem_product.mp hL
    obtain ⟨hb,_⟩ := mem_product.mp hH
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp hb).2
    omega
  have hsub : (L∪H).image diffOf⊆Icc 1 ((N/2:ℕ):ℤ)∩reverseDifferences A := by
    intro d hd
    obtain ⟨uv,huv,rfl⟩ := mem_image.mp hd
    rcases mem_union.mp huv with hL|hH
    · obtain ⟨hm,hl⟩ := mem_filter.mp hL
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨ha,hsa⟩ := mem_filter.mp ha
      obtain ⟨hb,hsb⟩ := mem_filter.mp hb
      have h1 := hbox _ ha
      have h2 := hbox _ hb
      change uv.1<uv.2 at hl
      refine mem_inter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
      · unfold diffOf
        omega
      · unfold diffOf
        omega
      · rw [reverseDifferences_eq_image]
        exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hl⟩,rfl⟩
    · obtain ⟨hm,hl⟩ := mem_filter.mp hH
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      obtain ⟨ha,hsa⟩ := mem_filter.mp ha
      obtain ⟨hb,hsb⟩ := mem_filter.mp hb
      have h1 := hbox _ ha
      have h2 := hbox _ hb
      change uv.1<uv.2 at hl
      refine mem_inter.mpr ⟨mem_Icc.mpr ⟨?_,?_⟩,?_⟩
      · unfold diffOf
        omega
      · unfold diffOf
        omega
      · rw [reverseDifferences_eq_image]
        exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hl⟩,rfl⟩
  have hA : L∪H⊆sortedPairs A := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact sortedPairs_mono (filter_subset _ _) hx
    · exact sortedPairs_mono (filter_subset _ _) hx
  have hInj : Set.InjOn diffOf (((L∪H):Finset (ℤ×ℤ)):Set (ℤ×ℤ)) :=
    fun x hx y hy he=>diffOf_inj hS (hA hx) (hA hy) he
  have hh := card_le_card hsub
  rw [card_image_iff.mpr hInj,card_union_of_disjoint hdis] at hh
  change (sortedPairs (lowerHalf A N)).card+(sortedPairs (upperHalf A N)).card≤_ at hh
  simpa only [sortedPairs_card] using hh

private theorem unspentInterval_card {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    (unspentInterval A N).card=N-A.card.choose 2 := by
  have hs : reverseDifferences A⊆Icc 1 (N:ℤ) := by
    rw [reverseDifferences_eq_image]
    intro d hd
    obtain ⟨uv,huv,rfl⟩ := mem_image.mp hd
    obtain ⟨hm,hl⟩ := mem_filter.mp huv
    obtain ⟨ha,hb⟩ := mem_product.mp hm
    have h1 := hbox _ ha
    have h2 := hbox _ hb
    change uv.1<uv.2 at hl
    exact mem_Icc.mpr ⟨by unfold diffOf; omega,by unfold diffOf; omega⟩
  unfold unspentInterval
  rw [card_sdiff_of_subset hs,reverseDifferences_card hS]
  simp [Int.card_Icc]

private theorem shortUnspent_card_bound {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    (shortUnspent A N).card≤N/2-
      ((lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2) := by
  have hEq : shortUnspent A N=Icc 1 ((N/2:ℕ):ℤ) \ reverseDifferences A := by
    ext p
    simp only [shortUnspent,unspentInterval,mem_filter,mem_sdiff,mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp1,hpN⟩,hd⟩,hs⟩
      exact ⟨⟨hp1,by omega⟩,hd⟩
    · rintro ⟨⟨hp1,hpN⟩,hd⟩
      exact ⟨⟨⟨hp1,by omega⟩,hd⟩,by omega⟩
  have hEq' : Icc 1 ((N/2:ℕ):ℤ) \ reverseDifferences A =
      Icc 1 ((N/2:ℕ):ℤ) \ (Icc 1 ((N/2:ℕ):ℤ)∩reverseDifferences A) := by
    ext p
    simp only [mem_sdiff,mem_inter]
    tauto
  have hsub : Icc 1 ((N/2:ℕ):ℤ)∩reverseDifferences A⊆Icc 1 ((N/2:ℕ):ℤ) :=
    inter_subset_left
  rw [hEq,hEq',card_sdiff_of_subset hsub]
  have hh := diff_short_cover hS hbox
  have hcard : (Icc 1 ((N/2:ℕ):ℤ)).card=N/2 := by
    rw [Int.card_Icc]
    have he : ((N/2:ℕ):ℤ)+1-1=((N/2:ℕ):ℤ) := by omega
    exact congrArg Int.toNat he
  rw [hcard]
  omega

private theorem split_card (A : Finset ℤ) (N : ℕ) :
    (lowerHalf A N).card+(upperHalf A N).card=A.card := by
  have he : lowerHalf A N∪upperHalf A N=A := by
    ext x
    simp only [lowerHalf,upperHalf,mem_union,mem_filter]
    have hx : 2*x≤(N:ℤ) ∨ (N:ℤ)<2*x := le_or_gt _ _
    tauto
  have hd : Disjoint (lowerHalf A N) (upperHalf A N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  rw [← card_union_of_disjoint hd,he]

private theorem lag_split_card (A : Finset ℤ) (N : ℕ) :
    (shortUnspent A N).card+(longUnspent A N).card=(unspentInterval A N).card := by
  have he : shortUnspent A N∪longUnspent A N=unspentInterval A N := by
    ext x
    simp only [shortUnspent,longUnspent,mem_union,mem_filter]
    have hx : 2*x≤(N:ℤ) ∨ (N:ℤ)<2*x := le_or_gt _ _
    tauto
  have hd : Disjoint (shortUnspent A N) (longUnspent A N) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  rw [← card_union_of_disjoint hd,he]

/-- Finite midpoint density bound, using the actual two half populations. -/
theorem globalFiberRecords_half_density {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    let U := N-A.card.choose 2
    let S := N/2-((lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2)
    (globalFiberRecords A).card≤2*(U.choose 2-(U-S).choose 2) := by
  dsimp only
  have h0 := globalFiberRecords_short_tariff hS hbox
  have h1 := unspentInterval_card hS hbox
  have h2 := shortUnspent_card_bound hS hbox
  have h3 := lag_split_card A N
  have hlo : N-A.card.choose 2-
    (N/2-((lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2))≤
      (longUnspent A N).card := by omega
  have hq := Nat.choose_le_choose 2 hlo
  rw [h1] at h0
  omega

#print axioms globalFiberRecords_half_density

private theorem twice_choose_two (n : ℕ) : 2*n.choose 2=n*(n-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ]
    simp only [Nat.choose_one_right,Nat.succ_sub_one]
    rw [Nat.mul_add,ih]
    cases n with
    | zero => decide
    | succ n =>
      simp only [Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring

private theorem choose_split_identity (a b : ℕ) :
    (a+b).choose 2=a.choose 2+b.choose 2+a*b := by
  rcases a with _|a <;> rcases b with _|b
  · simp
  · simp
  · simp
  · have h1 := twice_choose_two (a.succ+b.succ)
    have h2 := twice_choose_two a.succ
    have h3 := twice_choose_two b.succ
    have hsub : a.succ+b.succ-1=a+b+1 := by omega
    rw [hsub] at h1
    simp only [Nat.succ_sub_one,Nat.succ_eq_add_one] at h1 h2 h3 ⊢
    nlinarith

private theorem cross_product_balanced (a b : ℕ) :
    a*b≤((a+b)/2)*(a+b-(a+b)/2) := by
  let s := (a+b)/2
  let t := a+b-s
  have hst : s ≤ t := by unfold s t; omega
  have hab : s+t=a+b := by unfold s t; omega
  have help (x y : ℕ) (hxy : x+y=a+b) (hx : x ≤ s) : x*y≤s*t := by
    have hx' : x ≤ t := hx.trans hst
    have hsum : (s:ℤ)+t=x+y := by
      exact_mod_cast hab.trans hxy.symm
    have hmul := congrArg (fun z : ℤ=>(x:ℤ)*z) hsum
    have hn : 0≤((s:ℤ)-x)*((t:ℤ)-x) := mul_nonneg (by omega) (by omega)
    have hf : (x:ℤ)*y≤(s:ℤ)*t := by nlinarith
    exact_mod_cast hf
  change a*b ≤ s*t
  by_cases ha : a ≤ s
  · exact help a b rfl ha
  · have hb : b ≤ s := by unfold s at *; omega
    have hh := help b a (Nat.add_comm b a) hb
    simpa [Nat.mul_comm] using hh

/-- The extremal short-difference charge is minimized by balancing the
two half populations. This removes the actual split from the bound. -/
private theorem half_population_balance (A : Finset ℤ) (N : ℕ) :
    A.card.choose 2-(A.card/2)*(A.card-A.card/2)≤
      (lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2 := by
  let a := (lowerHalf A N).card
  let b := (upperHalf A N).card
  have hcard : a+b=A.card := split_card A N
  have h1 := choose_split_identity a b
  have h2 := cross_product_balanced a b
  rw [hcard] at h1 h2
  change _ ≤ a.choose 2+b.choose 2
  omega

/-- Density-only tariff: optimize over all half-populations of a set
of size n. For n/sqrt(N)→1 the right side is (3/16+o(1))N²,
rather than the unrestricted (1/4+o(1))N². -/
theorem globalFiberRecords_density_only {A : Finset ℤ} {N : ℕ}
    (hS : Sidon (fun m=>m∈A)) (hbox : ∀ a∈A,0≤a ∧ a≤(N:ℤ)) :
    let n := A.card
    let U := N-n.choose 2
    let B := n.choose 2-(n/2)*(n-n/2)
    let S := N/2-B
    (globalFiberRecords A).card≤2*(U.choose 2-(U-S).choose 2) := by
  dsimp only
  have h0 := globalFiberRecords_half_density hS hbox
  dsimp only at h0
  have h1 := half_population_balance A N
  have hh : N-A.card.choose 2-
    (N/2-(A.card.choose 2-(A.card/2)*(A.card-A.card/2)))≤
      N-A.card.choose 2-(N/2-
        ((lowerHalf A N).card.choose 2+(upperHalf A N).card.choose 2)) := by omega
  have hq := Nat.choose_le_choose 2 hh
  omega

/-- A near-minimal six-mark ruler: the actual fiber count is six and
the short-sum tariff gives ten, versus unrestricted ninety. -/
theorem density_control :
    let A : Finset ℤ := {0,1,6,8,18,21}
    (globalFiberRecords A).card=6 ∧
      (sumAdmissible A 21).card=5 ∧
      (unspentInterval A 21).card=6 ∧ (longUnspent A 21).card=4 ∧
      (lowerHalf A 21).card=4 ∧ (upperHalf A 21).card=2 := by
  decide +kernel

#print axioms globalFiberRecords_density_only
#print axioms density_control

end SidonLagSplit
