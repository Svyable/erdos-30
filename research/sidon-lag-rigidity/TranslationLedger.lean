/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationSharp

namespace SidonLagSplit
open Finset

def lagTriples (A : Finset ℤ) (y : ℤ) : Finset (Finset ℕ) :=
  (unspentLags A y).powersetCard 3

def triplePool (A P : Finset ℤ) : Finset (Finset ℕ) :=
  P.biUnion (lagTriples A)

def tripleOwners (A P : Finset ℤ) (T : Finset ℕ) : Finset ℤ :=
  P.filter fun y=>T∈lagTriples A y

def repeatedTriples (A P : Finset ℤ) : Finset (Finset ℕ) :=
  (triplePool A P).filter fun T=>1<(tripleOwners A P T).card

theorem lagTriple_realizes {A : Finset ℤ} {T : Finset ℕ} {y : ℤ}
    (hy : T∈lagTriples A y) : RealizesFin A T y := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hy
  refine ⟨hcard,?_⟩
  intro p hp
  have h := mem_filter.mp (hsub hp)
  exact ⟨Nat.pos_of_ne_zero h.2.1,mem_image.mp h.1⟩

theorem repeated_quartet_and_cap {A P : Finset ℤ}
    (hS : Sidon (fun m=>m∈A)) {T : Finset ℕ} (hT : T∈repeatedTriples A P) :
    QuartetTriple A T ∧ (tripleOwners A P T).card≤4 := by
  have hrep := (mem_filter.mp hT).2
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp hrep
  obtain ⟨Q,t,hQA,hQcard,ht,hall,d,hd,he⟩ :=
    finset_rigidity hS (lagTriple_realizes (mem_filter.mp hy).2)
      (lagTriple_realizes (mem_filter.mp hz).2) hyz
  refine ⟨⟨Q,d,t,hQA,hQcard,hd,ht,he⟩,?_⟩
  have hsub : tripleOwners A P T⊆Q.image (fun m=>t-m) := by
    intro w hw
    exact hall w (lagTriple_realizes (mem_filter.mp hw).2)
  have hle := (card_le_card hsub).trans card_image_le
  omega

theorem triplePool_subset {A P : Finset ℤ} {U : Finset ℕ}
    (hsub : ∀ y∈P,unspentLags A y⊆U) : triplePool A P⊆U.powersetCard 3 := by
  intro T hT
  obtain ⟨y,hy,hTy⟩ := mem_biUnion.mp hT
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hTy
  exact mem_powersetCard.mpr ⟨hs.trans (hsub y hy),hc⟩

private theorem filter_card_sum_ones {α : Type*} (S : Finset α)
    (q : α→Prop) [DecidablePred q] :
    (S.filter q).card=∑ x∈S, if q x then 1 else 0 := by
  rw [← sum_filter]
  simp

/-- Actual incidence count, not a bound on an independently maximized
profile. -/
theorem lag_triple_incidence_identity (A P : Finset ℤ) :
    ∑ y∈P,(unspentLags A y).card.choose 3 =
      ∑ T∈triplePool A P,(tripleOwners A P T).card := by
  have he : ∀ y∈P, lagTriples A y=
      (triplePool A P).filter (fun T=>T∈lagTriples A y) := by
    intro y hy
    ext T
    constructor
    · intro h
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨y,hy,h⟩,h⟩
    · exact fun h=>(mem_filter.mp h).2
  calc
    _ = ∑ y∈P, ∑ T∈triplePool A P, if T∈lagTriples A y then 1 else 0 := by
      apply sum_congr rfl
      intro y hy
      rw [← card_powersetCard]
      change (lagTriples A y).card=_
      exact (congrArg Finset.card (he y hy)).trans (filter_card_sum_ones _ _)
    _ = ∑ T∈triplePool A P, ∑ y∈P, if T∈lagTriples A y then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro T hT
      rw [tripleOwners,filter_card_sum_ones]

/-- The four-mirror cap and exact incidence ledger give an excess of at
most three per genuinely repeated triple. -/
theorem lag_triple_excess_bound {A P : Finset ℤ} (hS : Sidon (fun m=>m∈A)) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      (triplePool A P).card+3*(repeatedTriples A P).card := by
  rw [lag_triple_incidence_identity]
  have he : ∀ T∈triplePool A P,(tripleOwners A P T).card≤
      1+(if T∈repeatedTriples A P then 3 else 0) := by
    intro T hT
    by_cases hr : T∈repeatedTriples A P
    · have hc := (repeated_quartet_and_cap hS hr).2
      simp [hr]
      omega
    · have hn : ¬1<(tripleOwners A P T).card :=
        fun hh=>hr (mem_filter.mpr ⟨hT,hh⟩)
      simp [hr]
      omega
  have hh := sum_le_sum he
  have hf : (triplePool A P).filter (fun T=>T∈repeatedTriples A P)=repeatedTriples A P := by
    ext T
    simp only [mem_filter,repeatedTriples]
    tauto
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_filter,hf,
    sum_const,nsmul_eq_mul] at hh
  simpa [Nat.mul_comm] using hh

def orderedLagPairs (T : Finset ℕ) : Finset (ℕ×ℕ) :=
  (T ×ˢ T).filter fun pq=>pq.2<pq.1

def differencePairMap (pq : ℕ×ℕ) : ℤ×ℤ :=
  ((pq.1:ℤ)+pq.2,(pq.1:ℤ)-pq.2)

/-- Existence of the two actual disjoint old owners, not just membership
in an unsigned difference set. -/
def DisjointDifferenceOwners (A : Finset ℤ) (s t : ℤ) : Prop :=
  ∃ u v w z, u∈A ∧ v∈A ∧ w∈A ∧ z∈A ∧
    u≠w ∧ u≠z ∧ v≠w ∧ v≠z ∧ u-v=s ∧ w-z=t

noncomputable def admissibleLagPairs (A : Finset ℤ) (U : Finset ℕ) : Finset (ℕ×ℕ) := by
  classical
  exact (orderedLagPairs U).filter fun pq=>0<pq.2 ∧
    DisjointDifferenceOwners A (differencePairMap pq).1 (differencePairMap pq).2

noncomputable def admissibleDifferencePairs (A : Finset ℤ) (U : Finset ℕ) : Finset (ℤ×ℤ) :=
  (admissibleLagPairs A U).image differencePairMap

theorem differencePairMap_injective : Function.Injective differencePairMap := by
  rintro ⟨p,q⟩ ⟨p',q'⟩ h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change (p:ℤ)+q=(p':ℤ)+q' at h1
  change (p:ℤ)-q=(p':ℤ)-q' at h2
  exact Prod.ext (by omega) (by omega)

theorem signed_disjoint_owners {A : Finset ℤ} {a b c d s t : ℤ}
    (ha : a∈A) (hb : b∈A) (hc : c∈A) (hd : d∈A)
    (hac : a≠c) (had : a≠d) (hbc : b≠c) (hbd : b≠d)
    (h1 : Signed (a-b) s) (h2 : Signed (c-d) t) :
    DisjointDifferenceOwners A s t := by
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact ⟨a,b,c,d,ha,hb,hc,hd,hac,had,hbc,hbd,h1,h2⟩
  · exact ⟨a,b,d,c,ha,hb,hd,hc,had,hac,hbd,hbc,h1,by omega⟩
  · exact ⟨b,a,c,d,hb,ha,hc,hd,hbc,hbd,hac,had,by omega,h2⟩
  · exact ⟨b,a,d,c,hb,ha,hd,hc,hbd,hbc,had,hac,by omega,by omega⟩

/-- Each pair of a quartet's lag labels recovers two disjoint old
difference owners. This appends the sorted-orientation adapter to #103. -/
theorem quartet_lag_pair_owners {A : Finset ℤ} {T : Finset ℕ} {p q : ℕ}
    (hT : QuartetTriple A T) (hp : p∈T) (hq : q∈T) (hpq : q<p) :
    DisjointDifferenceOwners A ((p:ℤ)+q) ((p:ℤ)-q) := by
  obtain ⟨Q,d,t,hQA,hQcard,hd,ht,hTeq⟩ := hT
  rw [hTeq] at hp hq
  obtain ⟨a,b,c,hQeq,hab,hac,had,hbc,hbd,hcd,hSum,hp1,hq1⟩ :=
    order_quartet hQcard hd ht (ne_of_gt hpq) hp hq
  have ha : a∈A := hQA (by simp [hQeq])
  have hb : b∈A := hQA (by simp [hQeq])
  have hc : c∈A := hQA (by simp [hQeq])
  have hd' : d∈A := hQA hd
  rcases pair_magnitudes hSum hp1 hq1 with h|h
  · exact signed_disjoint_owners ha hb hc hd' hac had hbc hbd h.1 h.2
  · exact signed_disjoint_owners hc hd' ha hb hac.symm hbc.symm had.symm hbd.symm h.2 h.1

/-- Repeated triples cannot reuse any lag pair; transport all three
ordered lag pairs into the actual old-difference-pair ledger. -/
theorem repeated_triples_admissible_bound {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    3*(repeatedTriples A P).card≤(admissibleDifferencePairs A U).card := by
  classical
  let R := repeatedTriples A P
  have hdis : (R:Set (Finset ℕ)).PairwiseDisjoint orderedLagPairs := by
    intro T hT T' hT' hne
    change Disjoint (orderedLagPairs T) (orderedLagPairs T')
    rw [Finset.disjoint_left]
    rintro ⟨p,q⟩ hp hp'
    obtain ⟨hp,hlt⟩ := mem_filter.mp hp
    obtain ⟨hp',_⟩ := mem_filter.mp hp'
    obtain ⟨hp,hq⟩ := mem_product.mp hp
    obtain ⟨hp',hq'⟩ := mem_product.mp hp'
    exact hne (quartet_pair_determines hS (ne_of_gt hlt) (repeated_quartet_and_cap hS hT).1
      (repeated_quartet_and_cap hS hT').1 hp hq hp' hq')
  have hcard : ∀ T∈R,(orderedLagPairs T).card=3 := by
    intro T hT
    obtain ⟨y,hy,hTy⟩ := mem_biUnion.mp (mem_filter.mp hT).1
    have hc := (mem_powersetCard.mp hTy).2
    obtain ⟨p,q,r,hpq,hpr,hqr,hT'⟩ := card_eq_three.mp hc
    rw [hT']
    unfold orderedLagPairs
    rw [filter_card_sum_ones,sum_product]
    have hp : p∉({q,r}:Finset ℕ) := by simp [hpq,hpr]
    have hq : q∉({r}:Finset ℕ) := by simpa using hqr
    simp only [sum_insert hp,sum_insert hq,sum_singleton]
    split_ifs <;> omega
  have hsub' : R.biUnion orderedLagPairs⊆admissibleLagPairs A U := by
    rintro ⟨p,q⟩ hpq
    obtain ⟨T,hT,hpq⟩ := mem_biUnion.mp hpq
    obtain ⟨hpq,hlt⟩ := mem_filter.mp hpq
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨y,hy,hTy⟩ := mem_biUnion.mp (mem_filter.mp hT).1
    have hs := (mem_powersetCard.mp hTy).1.trans (hsub y hy)
    have hq0 := ((lagTriple_realizes hTy).2 q hq).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hs hp,hs hq⟩,hlt⟩,
      hq0,quartet_lag_pair_owners (repeated_quartet_and_cap hS hT).1 hp hq hlt⟩
  have hle := card_le_card hsub'
  rw [card_biUnion hdis,sum_congr rfl hcard,sum_const,nsmul_eq_mul] at hle
  unfold admissibleDifferencePairs
  rw [card_image_of_injective _ differencePairMap_injective]
  simpa [Nat.mul_comm] using hle

/-- First arbitrary-pool collision tariff: count only admissible pairs
of actual disjoint difference owners from the given lag pool. -/
theorem lag_triple_difference_tariff {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      U.card.choose 3+(admissibleDifferencePairs A U).card := by
  have h1 := lag_triple_excess_bound (P:=P) hS
  have h2 := repeated_triples_admissible_bound hS hsub
  have h3 := card_le_card (triplePool_subset hsub)
  rw [card_powersetCard] at h3
  omega

def saturatedPairs (A P : Finset ℤ) : Finset (ℤ×ℤ) :=
  (P ×ˢ P).filter fun yz=>yz.1<yz.2 ∧ (unspentCommon A yz.1 yz.2).card=3

def spentConflictPairs (A P : Finset ℤ) : Finset (ℤ×ℤ) :=
  (P ×ˢ P).filter fun yz=>yz.1<yz.2 ∧ yz.2-yz.1∈reverseDifferences A

theorem saturatedPairs_subset_conflicts {A P : Finset ℤ}
    (hS : Sidon (fun m=>m∈A)) : saturatedPairs A P⊆spentConflictPairs A P := by
  rintro ⟨y,z⟩ hyz
  obtain ⟨hm,hyz,h3⟩ := mem_filter.mp hyz
  exact mem_filter.mpr ⟨hm,hyz,unspent_three_forces_spent_step hS hyz h3⟩

/-- Second tariff: assign every noncanonical occurrence to the actual
saturated pair consisting of it and its canonical occurrence. -/
theorem lag_triple_actual_saturated_tariff {A P : Finset ℤ}
    (hS : Sidon (fun m=>m∈A)) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      (triplePool A P).card+(saturatedPairs A P).card := by
  classical
  let F := fun y=> (lagTriples A y).image fun T=>(T,y)
  let I := P.biUnion F
  let R := triplePool A P
  have hdis : (P:Set ℤ).PairwiseDisjoint F := by
    intro y hy z hz hyz
    change Disjoint (F y) (F z)
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    obtain ⟨T',hT',he⟩ := mem_image.mp hx'
    exact hyz (congrArg Prod.snd he).symm
  have hI : I.card=∑ y∈P,(unspentLags A y).card.choose 3 := by
    unfold I
    rw [card_biUnion hdis]
    apply sum_congr rfl
    intro y hy
    change ((lagTriples A y).image fun T=>(T,y)).card=_
    rw [card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)]
    exact card_powersetCard _ _
  have hchoose : ∀ T : Finset ℕ, ∃ y : ℤ, T∈R → y∈P ∧ T∈lagTriples A y := by
    intro T
    by_cases hT : T∈R
    · obtain ⟨y,hy,hTy⟩ := mem_biUnion.mp hT
      exact ⟨y,fun _=>⟨hy,hTy⟩⟩
    · exact ⟨0,fun ht=>False.elim (hT ht)⟩
  choose repr hrepr using hchoose
  let C := R.image fun T=>(T,repr T)
  have hC : C.card=R.card :=
    card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)
  have hCI : C⊆I := by
    intro x hx
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hx
    obtain ⟨hy,hTy⟩ := hrepr T hT
    exact mem_biUnion.mpr ⟨repr T,hy,mem_image.mpr ⟨T,hTy,rfl⟩⟩
  let D := I \ C
  let f := fun x : Finset ℕ×ℤ=>(min (repr x.1) x.2,max (repr x.1) x.2)
  have hdata (T : Finset ℕ) (y : ℤ) (hy : (T,y)∈D) :
      y∈P ∧ repr T∈P ∧ y≠repr T ∧
        T⊆unspentCommon A (min (repr T) y) (max (repr T) y) ∧ T.card=3 := by
    obtain ⟨hyI,hyC⟩ := mem_sdiff.mp hy
    obtain ⟨z,hz,hz'⟩ := mem_biUnion.mp hyI
    obtain ⟨T',hT',he⟩ := mem_image.mp hz'
    have hT' : T'=T := congrArg Prod.fst he
    have hz' : z=y := congrArg Prod.snd he
    subst T'
    subst z
    have hTR : T∈R := mem_biUnion.mpr ⟨y,hz,hT'⟩
    obtain ⟨hr,hTr⟩ := hrepr T hTR
    have hne : y≠repr T := by
      intro hh
      exact hyC (mem_image.mpr ⟨T,hTR,by rw [hh]⟩)
    obtain ⟨hTy,hcard⟩ := mem_powersetCard.mp hT'
    have hTr' := (mem_powersetCard.mp hTr).1
    refine ⟨hz,hr,hne,?_,hcard⟩
    rw [unspentCommon_inter]
    intro p hp
    by_cases hle : repr T≤y
    · rw [min_eq_left hle,max_eq_right hle]
      exact mem_inter.mpr ⟨hTr' hp,hTy hp⟩
    · have hle' : y≤repr T := by omega
      rw [min_eq_right hle',max_eq_left hle']
      exact mem_inter.mpr ⟨hTy hp,hTr' hp⟩
  have hfmem (T : Finset ℕ) (y : ℤ) (hy : (T,y)∈D) : f (T,y)∈saturatedPairs A P := by
    obtain ⟨hyP,hrP,hne,hTs,hT3⟩ := hdata T y hy
    have hlt : min (repr T) y < max (repr T) y := by omega
    have hle := (card_le_card (filter_subset (fun p : ℕ=>(p:ℤ)∉reverseDifferences A)
      (commonLags A (min (repr T) y) (max (repr T) y)))).trans
      (commonLags_card_le_three hS (ne_of_lt hlt))
    have hc := card_le_card hTs
    change (unspentCommon A (min (repr T) y) (max (repr T) y)).card≤3 at hle
    have h3 : (unspentCommon A (min (repr T) y) (max (repr T) y)).card=3 := by omega
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨?_,?_⟩,hlt,h3⟩
    · change min (repr T) y∈P
      by_cases h : repr T≤y
      · simpa [min_eq_left h] using hrP
      · simpa [min_eq_right (by omega : y≤repr T)] using hyP
    · change max (repr T) y∈P
      by_cases h : repr T≤y
      · simpa [max_eq_right h] using hyP
      · simpa [max_eq_left (by omega : y≤repr T)] using hrP
  have hfinj : Set.InjOn f (D:Set (Finset ℕ×ℤ)) := by
    rintro ⟨T,y⟩ hy ⟨T',z⟩ hz he
    obtain ⟨_,_,_,hs,hc⟩ := hdata T y hy
    obtain ⟨_,_,_,hs',hc'⟩ := hdata T' z hz
    have he1 := congrArg Prod.fst he
    have he2 := congrArg Prod.snd he
    change min (repr T) y=min (repr T') z at he1
    change max (repr T) y=max (repr T') z at he2
    have h3 := (mem_filter.mp (hfmem T y hy)).2.2
    change (unspentCommon A (min (repr T) y) (max (repr T) y)).card=3 at h3
    rw [← he1,← he2] at hs'
    have hT := eq_of_subset_of_card_le hs (by omega)
    have hT' := eq_of_subset_of_card_le hs' (by omega)
    have hEq : T=T' := hT.trans hT'.symm
    clear hT hT'
    subst T'
    have hsum := min_add_max (repr T) y
    have hsum' := min_add_max (repr T) z
    exact Prod.ext rfl (by omega)
  have hDsub : D.image f⊆saturatedPairs A P := by
    intro t ht
    obtain ⟨⟨T,y⟩,hy,rfl⟩ := mem_image.mp ht
    exact hfmem T y hy
  have hD := card_le_card hDsub
  rw [card_image_iff.mpr hfinj] at hD
  have hDcard : D.card=I.card-C.card := card_sdiff_of_subset hCI
  have hCIcard := card_le_card hCI
  change _ ≤ R.card+_
  omega

theorem lag_triple_saturated_pair_tariff {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      U.card.choose 3+(saturatedPairs A P).card := by
  have hh := lag_triple_actual_saturated_tariff (P:=P) hS
  have hR := card_le_card (triplePool_subset hsub)
  rw [card_powersetCard] at hR
  omega

theorem lag_triple_choose_tariff {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤ U.card.choose 3+
      min (admissibleDifferencePairs A U).card (saturatedPairs A P).card := by
  have h1 := lag_triple_difference_tariff hS hsub
  have h2 := lag_triple_saturated_pair_tariff hS hsub
  omega

/-- The exact reflected survivor seam: once at most one prescribed old
mark remains, every pair of its mirrors has an unspent displacement
relative to the retained old set. -/
theorem reflected_survivor_compatible {A J I : Finset ℤ} (t : ℤ)
    (hS : Sidon (fun m=>m∈A)) (hJ : J⊆A) (hI : I⊆A)
    (hs : (I∩J).card≤1) :
    ∀ y∈I.image (fun a=>t-a), ∀ z∈I.image (fun a=>t-a),
      y<z → z-y∉reverseDifferences J := by
  intro y hy z hz hyz hspent
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hz
  obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hspent
  obtain ⟨hm,_⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hm
  change u-v=(t-b)-(t-a) at he
  rcases hS u b a v (hJ hu) (hI hb) (hI ha) (hJ hv) (by omega) with h|h
  · have haJ : a∈J := h.1 ▸ hu
    have hbJ : b∈J := h.2.symm ▸ hv
    have hea := card_le_one.mp hs a (mem_inter.mpr ⟨ha,haJ⟩)
      b (mem_inter.mpr ⟨hb,hbJ⟩)
    omega
  · omega

theorem reflected_survivor_triple_packing {A J I : Finset ℤ} {U : Finset ℕ} (t : ℤ)
    (hS : Sidon (fun m=>m∈A)) (hJ : J⊆A) (hI : I⊆A)
    (hs : (I∩J).card≤1)
    (hsub : ∀ y∈I.image (fun a=>t-a),unspentLags J y⊆U) :
    ∑ a∈I,(unspentLags J (t-a)).card.choose 3≤U.card.choose 3 := by
  have hSJ : Sidon (fun m=>m∈J) :=
    fun a b c d ha hb hc hd he=>hS a b c d (hJ ha) (hJ hb) (hJ hc) (hJ hd) he
  have hh := compatible_lag_triple_packing hSJ
    (reflected_survivor_compatible t hS hJ hI hs) hsub
  rw [sum_image (fun a ha b hb he=>by omega)] at hh
  exact hh

#print axioms lag_triple_incidence_identity
#print axioms repeated_quartet_and_cap
#print axioms lag_triple_excess_bound
#print axioms quartet_lag_pair_owners
#print axioms repeated_triples_admissible_bound
#print axioms lag_triple_difference_tariff
#print axioms saturatedPairs_subset_conflicts
#print axioms lag_triple_saturated_pair_tariff
#print axioms lag_triple_choose_tariff
#print axioms reflected_survivor_compatible
#print axioms reflected_survivor_triple_packing

/-- On the actual triple pool, neither tariff pays nonexistent labels. -/
theorem lag_triple_actual_difference_tariff {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      (triplePool A P).card+(admissibleDifferencePairs A U).card := by
  have h1 := lag_triple_excess_bound (P:=P) hS
  have h2 := repeated_triples_admissible_bound hS hsub
  omega

#print axioms lag_triple_actual_difference_tariff

theorem lag_triple_actual_choose_tariff {A P : Finset ℤ} {U : Finset ℕ}
    (hS : Sidon (fun m=>m∈A)) (hsub : ∀ y∈P,unspentLags A y⊆U) :
    ∑ y∈P,(unspentLags A y).card.choose 3 ≤
      (triplePool A P).card+min (admissibleDifferencePairs A U).card (saturatedPairs A P).card := by
  have h1 := lag_triple_actual_difference_tariff hS hsub
  have h2 := lag_triple_actual_saturated_tariff (P:=P) hS
  omega

#print axioms lag_triple_actual_saturated_tariff
#print axioms lag_triple_actual_choose_tariff

/-- A reflected displacement is spent against retained old marks iff
both originals are still retained. No pairwise shadow overquotienting. -/
theorem reflected_step_spent_iff {A J : Finset ℤ} {a b : ℤ}
    (hS : Sidon (fun m=>m∈A)) (hJ : J⊆A) (ha : a∈A) (hb : b∈A) (hlt : b<a) :
    a-b∈reverseDifferences J ↔ a∈J ∧ b∈J := by
  constructor
  · intro hspent
    obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hspent
    obtain ⟨hm,_⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp hm
    change u-v=a-b at he
    rcases hS u b a v (hJ hu) hb ha (hJ hv) (by omega) with h|h
    · exact ⟨h.1 ▸ hu,h.2.symm ▸ hv⟩
    · omega
  · rintro ⟨haJ,hbJ⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨haJ,hbJ⟩,hlt⟩,rfl⟩

/-- The remaining potential for repeated triples among a reflected
candidate family is priced by pairs of original marks still retained. -/
theorem reflected_conflict_card_bound {A J I : Finset ℤ} (t : ℤ)
    (hS : Sidon (fun m=>m∈A)) (hJ : J⊆A) (hI : I⊆A) :
    (spentConflictPairs J (I.image fun a=>t-a)).card≤(I∩J).card.choose 2 := by
  let D := spentConflictPairs J (I.image fun a=>t-a)
  let f := fun yz : ℤ×ℤ=>({t-yz.1,t-yz.2}:Finset ℤ)
  have hs : D.image f⊆(I∩J).powersetCard 2 := by
    intro T hT
    obtain ⟨⟨y,z⟩,hyz,rfl⟩ := mem_image.mp hT
    obtain ⟨hm,hlt,hspent⟩ := mem_filter.mp hyz
    obtain ⟨hy,hz⟩ := mem_product.mp hm
    obtain ⟨a,ha,hae⟩ := mem_image.mp hy
    obtain ⟨b,hb,hbe⟩ := mem_image.mp hz
    change t-a=y at hae
    change t-b=z at hbe
    change y<z at hlt
    change z-y∈reverseDifferences J at hspent
    have hba : b<a := by omega
    have hsd : a-b=z-y := by omega
    rw [←hsd] at hspent
    obtain ⟨haJ,hbJ⟩ := (reflected_step_spent_iff hS hJ (hI ha) (hI hb) hba).mp hspent
    have h1 : t-y=a := by omega
    have h2 : t-z=b := by omega
    apply mem_powersetCard.mpr
    change ({t-y,t-z}:Finset ℤ)⊆I∩J ∧ ({t-y,t-z}:Finset ℤ).card=2
    rw [h1,h2]
    refine ⟨?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · exact mem_inter.mpr ⟨ha,haJ⟩
      · have he := mem_singleton.mp hx
        subst x
        exact mem_inter.mpr ⟨hb,hbJ⟩
    · simp [ne_of_gt hba]
  have hinj : Set.InjOn f (D:Set (ℤ×ℤ)) := by
    rintro ⟨y,z⟩ hyz ⟨y',z'⟩ hyz' he
    have hlt := (mem_filter.mp hyz).2.1
    have hlt' := (mem_filter.mp hyz').2.1
    change y<z at hlt
    change y'<z' at hlt'
    change ({t-y,t-z}:Finset ℤ)={t-y',t-z'} at he
    have h1 : t-y∈({t-y',t-z'}:Finset ℤ) := by rw [←he]; simp
    have h2 : t-z∈({t-y',t-z'}:Finset ℤ) := by rw [←he]; simp
    simp only [mem_insert,mem_singleton] at h1 h2
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;>
      first | exact Prod.ext (by omega) (by omega) | omega
  have hh := card_le_card hs
  rw [card_image_iff.mpr hinj,card_powersetCard] at hh
  exact hh

theorem reflected_survivor_collision_tariff {A J I : Finset ℤ} {U : Finset ℕ} (t : ℤ)
    (hS : Sidon (fun m=>m∈A)) (hJ : J⊆A) (hI : I⊆A)
    (hsub : ∀ y∈I.image (fun a=>t-a),unspentLags J y⊆U) :
    ∑ a∈I,(unspentLags J (t-a)).card.choose 3 ≤
      U.card.choose 3+(I∩J).card.choose 2 := by
  have hSJ : Sidon (fun m=>m∈J) :=
    fun a b c d ha hb hc hd he=>hS a b c d (hJ ha) (hJ hb) (hJ hc) (hJ hd) he
  have hh := lag_triple_saturated_pair_tariff hSJ hsub
  rw [sum_image (fun a ha b hb he=>by omega)] at hh
  have h1 := card_le_card (saturatedPairs_subset_conflicts (P:=I.image fun a=>t-a) hSJ)
  have h2 := reflected_conflict_card_bound t hS hJ hI
  omega

#print axioms reflected_step_spent_iff
#print axioms reflected_conflict_card_bound
#print axioms reflected_survivor_collision_tariff

end SidonLagSplit
