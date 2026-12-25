/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SignedLagRigidity

namespace SidonLagSplit
open Finset

/-- Shared strictly positive lags between two arbitrary centers. -/
def commonLags (A : Finset ℤ) (y z : ℤ) : Finset ℕ :=
  (LagTripleAt y A ∩ LagTripleAt z A).erase 0

def translationOwners (A : Finset ℤ) (y z : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun ab => ab.1-y=ab.2-z

def glideOwners (A : Finset ℤ) (y z : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun ab => ab.1+ab.2=y+z

def ownerLags (P : Finset (ℤ × ℤ)) (y : ℤ) : Finset ℕ :=
  (P.image fun ab => (ab.1-y).natAbs).erase 0

theorem mem_commonLags {A : Finset ℤ} {y z : ℤ} {p : ℕ} :
    p∈commonLags A y z ↔ p≠0 ∧ (∃ a∈A, (a-y).natAbs=p) ∧
      (∃ b∈A, (b-z).natAbs=p) := by
  simp [commonLags,LagTripleAt]

theorem mem_translationOwners {A : Finset ℤ} {y z a b : ℤ} :
    (a,b)∈translationOwners A y z ↔ a∈A ∧ b∈A ∧ a-y=b-z := by
  simp [translationOwners,and_assoc]

theorem mem_glideOwners {A : Finset ℤ} {y z a b : ℤ} :
    (a,b)∈glideOwners A y z ↔ a∈A ∧ b∈A ∧ a+b=y+z := by
  simp [glideOwners,and_assoc]

theorem mem_ownerLags {P : Finset (ℤ × ℤ)} {y : ℤ} {p : ℕ} :
    p∈ownerLags P y ↔ p≠0 ∧ ∃ a b, (a,b)∈P ∧ (a-y).natAbs=p := by
  simp only [ownerLags,mem_erase,mem_image]
  constructor
  · rintro ⟨hp,ab,hab,he⟩
    exact ⟨hp,ab.1,ab.2,hab,he⟩
  · rintro ⟨hp,a,b,hab,he⟩
    exact ⟨hp,(a,b),hab,he⟩

/-- Exact translation/glide partition, valid even before the Sidon premise.
It is a union rather than a disjoint union. -/
theorem commonLags_owner_union (A : Finset ℤ) (y z : ℤ) :
    commonLags A y z =
      ownerLags (translationOwners A y z) y ∪ ownerLags (glideOwners A y z) y := by
  ext p
  rw [mem_commonLags,mem_union,mem_ownerLags,mem_ownerLags]
  constructor
  · rintro ⟨hp,⟨a,ha,hap⟩,⟨b,hb,hbp⟩⟩
    have ha' : At (fun m => m∈A) y p a := ⟨ha,Int.natAbs_eq_iff.mp hap⟩
    have hb' : At (fun m => m∈A) z p b := ⟨hb,Int.natAbs_eq_iff.mp hbp⟩
    rcases signed_split ha' hb' with hs | hs
    · exact Or.inl ⟨hp,a,b,mem_translationOwners.mpr ⟨ha,hb,hs⟩,hap⟩
    · exact Or.inr ⟨hp,a,b,mem_glideOwners.mpr ⟨ha,hb,hs⟩,hap⟩
  · rintro (⟨hp,a,b,hab,hap⟩|⟨hp,a,b,hab,hap⟩)
    · obtain ⟨ha,hb,he⟩ := mem_translationOwners.mp hab
      exact ⟨hp,⟨a,ha,hap⟩,⟨b,hb,by rw [← he,hap]⟩⟩
    · obtain ⟨ha,hb,he⟩ := mem_glideOwners.mp hab
      have hh : b-z=-(a-y) := by omega
      exact ⟨hp,⟨a,ha,hap⟩,⟨b,hb,by rw [hh,Int.natAbs_neg,hap]⟩⟩

theorem translationOwners_card_le_one {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {y z : ℤ} (hyz : y≠z) : (translationOwners A y z).card≤1 := by
  rw [card_le_one]
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd
  obtain ⟨ha,hb,h1⟩ := mem_translationOwners.mp hab
  obtain ⟨hc,hd,h2⟩ := mem_translationOwners.mp hcd
  rcases hS a d c b ha hd hc hb (by omega) with he|he
  · exact Prod.ext he.1 he.2.symm
  · omega

theorem glideOwners_card_le_two {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    (y z : ℤ) : (glideOwners A y z).card≤2 := by
  by_cases h0 : (glideOwners A y z).card=0
  · omega
  obtain ⟨ab,hab⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  obtain ⟨a,b⟩ := ab
  obtain ⟨ha,hb,h1⟩ := mem_glideOwners.mp hab
  have hsub : glideOwners A y z⊆{(a,b),(b,a)} := by
    rintro ⟨c,d⟩ hcd
    obtain ⟨hc,hd,h2⟩ := mem_glideOwners.mp hcd
    rcases hS c d a b hc hd ha hb (by omega) with he|he
    · exact mem_insert.mpr (Or.inl (Prod.ext he.1 he.2))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (Prod.ext he.1 he.2)))
  have hle := card_le_card hsub
  have hh := card_insert_le (a,b) ({(b,a)} : Finset (ℤ×ℤ))
  simp only [card_singleton] at hh
  omega

theorem ownerLags_card_le (P : Finset (ℤ × ℤ)) (y : ℤ) :
    (ownerLags P y).card≤P.card := by
  exact (card_le_card (erase_subset _ _)).trans card_image_le

theorem commonLags_card_le_three {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {y z : ℤ} (hyz : y≠z) : (commonLags A y z).card≤3 := by
  rw [commonLags_owner_union]
  have ht := (ownerLags_card_le (translationOwners A y z) y).trans
    (translationOwners_card_le_one hS hyz)
  have hg := (ownerLags_card_le (glideOwners A y z) y).trans
    (glideOwners_card_le_two hS y z)
  have hu := card_union_le (ownerLags (translationOwners A y z) y)
    (ownerLags (glideOwners A y z) y)
  omega

/-- The two owner classes saturate precisely when all four old marks are
distinct; `v-u=z-y` prices translation and `c+e=y+z` prices reflection. -/
structure TranslationGlide (A : Finset ℤ) (y z u v c e : ℤ) : Prop where
  hu : u∈A
  hv : v∈A
  hc : c∈A
  he : e∈A
  huv : u≠v
  huc : u≠c
  hue : u≠e
  hvc : v≠c
  hve : v≠e
  hce : c≠e
  step : v-u=z-y
  axis : c+e=y+z

def candidateLags (u c e y : ℤ) : Finset ℕ :=
  {(u-y).natAbs,(c-y).natAbs,(e-y).natAbs}

/-- Reverse construction and exact signature, using actual owners rather
than just the unsigned difference shadow. -/
theorem translationGlide_signature {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {y z u v c e : ℤ} (hyz : y≠z) (h : TranslationGlide A y z u v c e) :
    commonLags A y z = candidateLags u c e y ∧ (candidateLags u c e y).card=3 := by
  let p := (u-y).natAbs
  let q := (c-y).natAbs
  let r := (e-y).natAbs
  have hd := h.step
  have hs := h.axis
  have hpu : Signed (u-y) p := Int.natAbs_eq_iff.mp rfl
  have hqc : Signed (c-y) q := Int.natAbs_eq_iff.mp rfl
  have hre : Signed (e-y) r := Int.natAbs_eq_iff.mp rfl
  have hp : p≠0 := by
    intro hp0
    rw [hp0] at hpu
    have hh : u+v=c+e := by rcases hpu with hh|hh <;> omega
    rcases hS u v c e h.hu h.hv h.hc h.he hh with he|he
    · exact h.huc he.1
    · exact h.hue he.1
  have hq : q≠0 := by
    intro hq0
    rw [hq0] at hqc
    have hh : u+e=v+c := by rcases hqc with hh|hh <;> omega
    rcases hS u e v c h.hu h.he h.hv h.hc hh with he|he
    · exact h.huv he.1
    · exact h.huc he.1
  have hr : r≠0 := by
    intro hr0
    rw [hr0] at hre
    have hh : u+c=v+e := by rcases hre with hh|hh <;> omega
    rcases hS u c v e h.hu h.hc h.hv h.he hh with he|he
    · exact h.huv he.1
    · exact h.hue he.1
  have hpq : p≠q := by
    intro he
    rw [he] at hpu
    have h1 := h.huc
    have h2 := h.hve
    rcases hpu with hh|hh <;> rcases hqc with hj|hj <;> omega
  have hpr : p≠r := by
    intro he
    rw [he] at hpu
    have h1 := h.hue
    have h2 := h.hvc
    rcases hpu with hh|hh <;> rcases hre with hj|hj <;> omega
  have hqr : q≠r := by
    intro he
    rw [he] at hqc
    have h1 := h.hce
    rcases hqc with hh|hh <;> rcases hre with hj|hj <;> omega
  have hpT : p∈commonLags A y z := mem_commonLags.mpr
    ⟨hp,⟨u,h.hu,rfl⟩,⟨v,h.hv,by change (v-z).natAbs=(u-y).natAbs; rw [show v-z=u-y by omega]⟩⟩
  have hqT : q∈commonLags A y z := mem_commonLags.mpr
    ⟨hq,⟨c,h.hc,rfl⟩,⟨e,h.he,by change (e-z).natAbs=(c-y).natAbs; rw [show e-z=-(c-y) by omega,Int.natAbs_neg]⟩⟩
  have hrT : r∈commonLags A y z := mem_commonLags.mpr
    ⟨hr,⟨e,h.he,rfl⟩,⟨c,h.hc,by change (c-z).natAbs=(e-y).natAbs; rw [show c-z=-(e-y) by omega,Int.natAbs_neg]⟩⟩
  have hsub : candidateLags u c e y⊆commonLags A y z := by
    change ({p,q,r}:Finset ℕ)⊆_
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact hpT
    · exact hqT
    · exact hrT
  have hc3 : (candidateLags u c e y).card=3 := by
    change ({p,q,r}:Finset ℕ).card=3
    simp [hpq,hpr,hqr]
  have hle := commonLags_card_le_three hS hyz
  exact ⟨(eq_of_subset_of_card_le hsub (by omega)).symm,hc3⟩

theorem commonLags_three_iff {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {y z : ℤ} (hyz : y≠z) :
    (commonLags A y z).card=3 ↔ ∃ u v c e, TranslationGlide A y z u v c e := by
  constructor
  · intro hm
    let T := commonLags A y z
    have hy : RealizesFin A T y := ⟨hm,fun p hp =>
      ⟨Nat.pos_of_ne_zero (mem_commonLags.mp hp).1,(mem_commonLags.mp hp).2.1⟩⟩
    have hz : RealizesFin A T z := ⟨hm,fun p hp =>
      ⟨Nat.pos_of_ne_zero (mem_commonLags.mp hp).1,(mem_commonLags.mp hp).2.2⟩⟩
    obtain ⟨p,q,r,hpq,hpr,hqr,hT⟩ := card_eq_three.mp hy.1
    have hp : (0:ℤ)<p := by exact_mod_cast (hy.2 p (by rw [hT]; simp)).1
    have hq : (0:ℤ)<q := by exact_mod_cast (hy.2 q (by rw [hT]; simp)).1
    have hr : (0:ℤ)<r := by exact_mod_cast (hy.2 r (by rw [hT]; simp)).1
    have hpq' : (p:ℤ)≠q := by exact_mod_cast hpq
    have hpr' : (p:ℤ)≠r := by exact_mod_cast hpr
    have hqr' : (q:ℤ)≠r := by exact_mod_cast hqr
    obtain ⟨h,_⟩ := global_mirror_rigidity hS hyz hp hq hr hpq' hpr' hqr'
      (realizes_fin_triple hT hy) (realizes_fin_triple hT hz)
    refine ⟨h.c,h.d,h.a,h.b,⟨h.mc,h.md,h.ma,h.mb,h.cd,h.ac.symm,h.bc.symm,
      h.ad.symm,h.bd.symm,h.ab,?_,?_⟩⟩
    · have hy := h.yMirror
      have hz := h.zMirror
      omega
    · have hy := h.yMirror
      have hz := h.zMirror
      have hs := h.halfSum
      omega
  · rintro ⟨u,v,c,e,h⟩
    obtain ⟨he,hc⟩ := translationGlide_signature hS hyz h
    rw [he,hc]

/-- Unspent means globally absent from the old positive difference set,
not merely unused by one chosen owner. -/
def unspentCommon (A : Finset ℤ) (y z : ℤ) : Finset ℕ :=
  (commonLags A y z).filter fun p => (p:ℤ)∉reverseDifferences A

theorem unspentCommon_three_iff {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {y z : ℤ} (hyz : y≠z) :
    (unspentCommon A y z).card=3 ↔
      ∃ u v c e, TranslationGlide A y z u v c e ∧
        ∀ p∈candidateLags u c e y, (p:ℤ)∉reverseDifferences A := by
  constructor
  · intro hc
    have hsub : unspentCommon A y z⊆commonLags A y z := filter_subset _ _
    have hle := card_le_card hsub
    have hmax := commonLags_card_le_three hS hyz
    have hraw : (commonLags A y z).card=3 := by omega
    obtain ⟨u,v,c,e,h⟩ := (commonLags_three_iff hS hyz).mp hraw
    have he := (translationGlide_signature hS hyz h).1
    have hf := eq_of_subset_of_card_le hsub (by omega)
    refine ⟨u,v,c,e,h,?_⟩
    intro p hp
    rw [← he,← hf] at hp
    exact (mem_filter.mp hp).2
  · rintro ⟨u,v,c,e,h,hu⟩
    obtain ⟨he,hc⟩ := translationGlide_signature hS hyz h
    have hh : unspentCommon A y z=candidateLags u c e y := by
      ext p
      simp only [unspentCommon,mem_filter,he]
      exact ⟨And.left,fun h=>⟨h,hu p h⟩⟩
    rw [hh,hc]

/-- The only input to the fixed-displacement fiber is the unique old
difference owner and a sorted, disjoint pair of matching parity. -/
def translationPairs (A : Finset ℤ) (u v d : ℤ) : Finset (ℤ × ℤ) :=
  ((((A.erase u).erase v) ×ˢ ((A.erase u).erase v))).filter
    fun ce => ce.1<ce.2 ∧ (ce.1+ce.2-d)%2=0

def centerOf (d : ℤ) (ce : ℤ × ℤ) : ℤ := (ce.1+ce.2-d)/2

def admissiblePairs (A : Finset ℤ) (u v d : ℤ) : Finset (ℤ × ℤ) :=
  (translationPairs A u v d).filter fun ce =>
    ∀ p∈candidateLags u ce.1 ce.2 (centerOf d ce), (p:ℤ)∉reverseDifferences A

def saturatedCenters (A : Finset ℤ) (u v d : ℤ) : Finset ℤ :=
  (translationPairs A u v d).image (centerOf d)

def unspentSaturatedCenters (A : Finset ℤ) (u v d : ℤ) : Finset ℤ :=
  (admissiblePairs A u v d).image (centerOf d)

theorem mem_translationPairs {A : Finset ℤ} {u v d c e : ℤ} :
    (c,e)∈translationPairs A u v d ↔ c∈A ∧ e∈A ∧ c≠u ∧ c≠v ∧ e≠u ∧ e≠v ∧
      c<e ∧ (c+e-d)%2=0 := by
  simp only [translationPairs,mem_filter,mem_product,mem_erase]
  tauto

theorem translation_pair_center_sum {A : Finset ℤ} {u v d : ℤ} {ce : ℤ×ℤ}
    (h : ce∈translationPairs A u v d) : ce.1+ce.2=2*centerOf d ce+d := by
  have hp := (mem_translationPairs.mp h).2.2.2.2.2.2.2
  unfold centerOf
  omega

theorem translation_owner_unique {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {u v u' v' d : ℤ} (hd : 0<d) (hu : u∈A) (hv : v∈A)
    (hu' : u'∈A) (hv' : v'∈A) (h1 : v-u=d) (h2 : v'-u'=d) :
    u'=u ∧ v'=v := by
  rcases hS u' v u v' hu' hv hu hv' (by omega) with h|h
  · exact ⟨h.1,h.2.symm⟩
  · omega

theorem translation_pair_witness {A : Finset ℤ} {u v d c e : ℤ}
    (hd : 0<d) (hu : u∈A) (hv : v∈A) (hstep : v-u=d)
    (h : (c,e)∈translationPairs A u v d) :
    TranslationGlide A (centerOf d (c,e)) (centerOf d (c,e)+d) u v c e := by
  obtain ⟨hc,he,hcu,hcv,heu,hev,hce,hpar⟩ := mem_translationPairs.mp h
  have hsum := translation_pair_center_sum h
  exact ⟨hu,hv,hc,he,by omega,hcu.symm,heu.symm,hcv.symm,hev.symm,by omega,
    by omega,by omega⟩

theorem centerOf_injective {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    (u v d : ℤ) : Set.InjOn (centerOf d) (translationPairs A u v d : Set (ℤ×ℤ)) := by
  rintro ⟨c,e⟩ hce ⟨f,g⟩ hfg heq
  obtain ⟨hc,he,_,_,_,_,hce',_⟩ := mem_translationPairs.mp hce
  obtain ⟨hf,hg,_,_,_,_,hfg',_⟩ := mem_translationPairs.mp hfg
  have hs := translation_pair_center_sum hce
  have ht := translation_pair_center_sum hfg
  change c+e=2*centerOf d (c,e)+d at hs
  change f+g=2*centerOf d (f,g)+d at ht
  rcases hS c e f g hc he hf hg (by omega) with h|h
  · exact Prod.ext h.1 h.2
  · omega

theorem saturatedCenters_card {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) (u v d : ℤ) :
    (saturatedCenters A u v d).card=(translationPairs A u v d).card :=
  card_image_iff.mpr (centerOf_injective hS u v d)

theorem unspentSaturatedCenters_card {A : Finset ℤ} (hS : Sidon (fun m=>m∈A)) (u v d : ℤ) :
    (unspentSaturatedCenters A u v d).card=(admissiblePairs A u v d).card := by
  apply card_image_iff.mpr
  intro a ha b hb he
  exact centerOf_injective hS u v d (mem_filter.mp ha).1 (mem_filter.mp hb).1 he

theorem candidateLags_swap (u c e y : ℤ) :
    candidateLags u c e y=candidateLags u e c y := by
  ext p
  simp only [candidateLags,mem_insert,mem_singleton]
  tauto

/-- Exact raw translation fiber, with no interval or density premise. -/
theorem saturatedCenters_spec {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {u v d y : ℤ} (hd : 0<d) (hu : u∈A) (hv : v∈A) (hstep : v-u=d) :
    y∈saturatedCenters A u v d ↔ (commonLags A y (y+d)).card=3 := by
  have hyz : y≠y+d := by omega
  constructor
  · intro h
    obtain ⟨⟨c,e⟩,hp,rfl⟩ := mem_image.mp h
    exact (commonLags_three_iff hS (by omega)).mpr
      ⟨u,v,c,e,translation_pair_witness hd hu hv hstep hp⟩
  · intro h
    obtain ⟨u',v',c,e,hq⟩ := (commonLags_three_iff hS hyz).mp h
    have hs := hq.step
    obtain ⟨he1,he2⟩ := translation_owner_unique hS hd hu hv hq.hu hq.hv hstep (by omega)
    subst u'; subst v'
    have haxis := hq.axis
    have hce := hq.hce
    by_cases hc : c<e
    · have hp : (c,e)∈translationPairs A u v d := mem_translationPairs.mpr
        ⟨hq.hc,hq.he,hq.huc.symm,hq.hvc.symm,hq.hue.symm,hq.hve.symm,hc,by omega⟩
      exact mem_image.mpr ⟨(c,e),hp,by unfold centerOf; omega⟩
    · have hp : (e,c)∈translationPairs A u v d := mem_translationPairs.mpr
        ⟨hq.he,hq.hc,hq.hue.symm,hq.hve.symm,hq.huc.symm,hq.hvc.symm,by omega,by omega⟩
      exact mem_image.mpr ⟨(e,c),hp,by unfold centerOf; omega⟩

/-- Exact *unspent* translation fiber. The filter uses the three induced
candidate lags, so no global unspent constraint is lost in quotienting. -/
theorem unspentSaturatedCenters_spec {A : Finset ℤ} (hS : Sidon (fun m=>m∈A))
    {u v d y : ℤ} (hd : 0<d) (hu : u∈A) (hv : v∈A) (hstep : v-u=d) :
    y∈unspentSaturatedCenters A u v d ↔ (unspentCommon A y (y+d)).card=3 := by
  have hyz : y≠y+d := by omega
  constructor
  · intro h
    obtain ⟨⟨c,e⟩,hp,rfl⟩ := mem_image.mp h
    obtain ⟨hp,hu'⟩ := mem_filter.mp hp
    exact (unspentCommon_three_iff hS (by omega)).mpr
      ⟨u,v,c,e,translation_pair_witness hd hu hv hstep hp,hu'⟩
  · intro h
    obtain ⟨u',v',c,e,hq,hunspent⟩ := (unspentCommon_three_iff hS hyz).mp h
    have hs := hq.step
    obtain ⟨he1,he2⟩ := translation_owner_unique hS hd hu hv hq.hu hq.hv hstep (by omega)
    subst u'; subst v'
    have haxis := hq.axis
    have hce := hq.hce
    by_cases hc : c<e
    · have hp : (c,e)∈translationPairs A u v d := mem_translationPairs.mpr
        ⟨hq.hc,hq.he,hq.huc.symm,hq.hvc.symm,hq.hue.symm,hq.hve.symm,hc,by omega⟩
      have hy' : centerOf d (c,e)=y := by unfold centerOf; omega
      refine mem_image.mpr ⟨(c,e),mem_filter.mpr ⟨hp,?_⟩,hy'⟩
      change ∀ p∈candidateLags u c e (centerOf d (c,e)), (p:ℤ)∉reverseDifferences A
      rw [hy']
      exact hunspent
    · have hp : (e,c)∈translationPairs A u v d := mem_translationPairs.mpr
        ⟨hq.he,hq.hc,hq.hue.symm,hq.hve.symm,hq.huc.symm,hq.hvc.symm,by omega,by omega⟩
      have hy' : centerOf d (e,c)=y := by unfold centerOf; omega
      refine mem_image.mpr ⟨(e,c),mem_filter.mpr ⟨hp,?_⟩,hy'⟩
      change ∀ p∈candidateLags u e c (centerOf d (e,c)), (p:ℤ)∉reverseDifferences A
      rw [hy',candidateLags_swap]
      exact hunspent

/-- Same complete unsigned old-difference shadow, same displacement,
same raw fiber size, different exact unspent fiber cardinalities. -/
theorem homometric_translation_fiber_control :
    reverseDifferences reverseBloomA=reverseDifferences reverseBloomB ∧
    (saturatedCenters reverseBloomA 8 24 16).card=6 ∧
    (saturatedCenters reverseBloomB 0 16 16).card=6 ∧
    unspentSaturatedCenters reverseBloomA 8 24 16={-7,3,9,19} ∧
    unspentSaturatedCenters reverseBloomB 0 16 16=∅ ∧
    unspentSaturatedCenters reverseBloomA 2 34 32=∅ ∧
    unspentSaturatedCenters reverseBloomB 2 34 32={-5,-3,3,5} := by decide

#print axioms commonLags_owner_union
#print axioms commonLags_card_le_three
#print axioms translationGlide_signature
#print axioms commonLags_three_iff
#print axioms unspentCommon_three_iff
#print axioms centerOf_injective
#print axioms saturatedCenters_card
#print axioms unspentSaturatedCenters_card
#print axioms saturatedCenters_spec
#print axioms unspentSaturatedCenters_spec
#print axioms homometric_translation_fiber_control

end SidonLagSplit
