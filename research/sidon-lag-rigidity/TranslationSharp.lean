/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationFiber

namespace SidonLagSplit
open Finset

/-- Adding a nonnegative mark above twice the previous upper endpoint
preserves the full sum-Sidon predicate, including double sums. -/
theorem sidon_insert_far {A : Finset ℤ} {M N : ℤ}
    (hS : Sidon (fun m=>m∈A))
    (hr : ∀ a∈A, 0≤a ∧ a≤M) (hN : 2*M<N) :
    Sidon (fun m=>m∈insert N A) := by
  intro a b c d ha hb hc hd he
  simp only [mem_insert] at ha hb hc hd
  rcases ha with rfl|ha <;> rcases hb with rfl|hb <;>
    rcases hc with rfl|hc <;> rcases hd with rfl|hd
  all_goals
    first
    | exact hS _ _ _ _ ha hb hc hd he
    | (try have ha' := hr _ ha)
      (try have hb' := hr _ hb)
      (try have hc' := hr _ hc)
      (try have hd' := hr _ hd)
      omega

/-- A finite Sidon set with designated owner 0,2 and any prescribed
number of complementary nonnegative multiples of four. -/
theorem even_fiber_sidon (n : ℕ) :
    ∃ A : Finset ℤ, A.card=n+2 ∧ Sidon (fun m=>m∈A) ∧
      (0:ℤ)∈A ∧ (2:ℤ)∈A ∧ ∀ a∈A, 0≤a ∧ (a=2 ∨ a%4=0) := by
  induction n with
  | zero =>
    refine ⟨{0,2},by decide,?_,by decide,by decide,?_⟩
    · intro a b c d ha hb hc hd he
      simp only [mem_insert,mem_singleton] at ha hb hc hd
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
        rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> omega
    · intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl|rfl <;> decide
  | succ n ih =>
    obtain ⟨A,hcard,hS,h0,h2,hprop⟩ := ih
    let M := A.max' ⟨0,h0⟩
    let N := 4*(M+1)
    have hM : 0≤M := A.le_max' 0 h0
    have hr : ∀ a∈A, 0≤a ∧ a≤M := fun a ha=>⟨(hprop a ha).1,A.le_max' a ha⟩
    have hN : 2*M<N := by unfold N; omega
    have hnA : N∉A := by
      intro hh
      have hh' := (hr N hh).2
      omega
    refine ⟨insert N A,?_,sidon_insert_far hS hr hN,mem_insert_of_mem h0,mem_insert_of_mem h2,?_⟩
    · rw [card_insert_of_notMem hnA,hcard]
      omega
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · unfold N
        omega
      · exact hprop a ha

/-- Exact raw-pair count whenever every complementary pair has the right
parity. The lower bound maps unordered two-subsets to sorted pairs. -/
theorem translationPairs_card_eq_choose_of_parity {A : Finset ℤ} {u v d : ℤ}
    (hu : u∈A) (hv : v∈A) (huv : u≠v)
    (hpar : ∀ c∈(A.erase u).erase v, ∀ e∈(A.erase u).erase v, (c+e-d)%2=0) :
    (translationPairs A u v d).card=(A.card-2).choose 2 := by
  classical
  let C := (A.erase u).erase v
  let F := C.powersetCard 2
  let P := translationPairs A u v d
  have hchoose : ∀ T : Finset ℤ, ∃ ce : ℤ×ℤ, T∈F →
      ce∈P ∧ T={ce.1,ce.2} := by
    intro T
    by_cases hT : T∈F
    · obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hT
      obtain ⟨c,e,hce,hTeq⟩ := card_eq_two.mp hcard
      have hcC : c∈C := hsub (by rw [hTeq]; simp)
      have heC : e∈C := hsub (by rw [hTeq]; simp)
      obtain ⟨hcv,hc'⟩ := mem_erase.mp hcC
      obtain ⟨hcu,hc⟩ := mem_erase.mp hc'
      obtain ⟨hev,he'⟩ := mem_erase.mp heC
      obtain ⟨heu,he⟩ := mem_erase.mp he'
      by_cases hlt : c<e
      · refine ⟨(c,e),fun _=>⟨mem_translationPairs.mpr
          ⟨hc,he,hcu,hcv,heu,hev,hlt,hpar c hcC e heC⟩,hTeq⟩⟩
      · have hlt' : e<c := by omega
        refine ⟨(e,c),fun _=>⟨mem_translationPairs.mpr
          ⟨he,hc,heu,hev,hcu,hcv,hlt',hpar e heC c hcC⟩,?_⟩⟩
        rw [hTeq]
        ext x
        simp only [mem_insert,mem_singleton]
        tauto
    · exact ⟨(u,v),fun h=>False.elim (hT h)⟩
  choose f hf using hchoose
  have hinj : Set.InjOn f (F : Set (Finset ℤ)) := by
    intro T hT T' hT' he
    have h1 := (hf T hT).2
    have h2 := (hf T' hT').2
    rw [he] at h1
    exact h1.trans h2.symm
  have hsub : F.image f⊆P := by
    intro ce hce
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hce
    exact (hf T hT).1
  have hle := card_le_card hsub
  rw [card_image_iff.mpr hinj] at hle
  change (C.powersetCard 2).card≤(translationPairs A u v d).card at hle
  rw [card_powersetCard] at hle
  have hC : C.card=A.card-2 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨huv.symm,hv⟩),card_erase_of_mem hu]
    omega
  rw [hC] at hle
  exact le_antisymm (translationPairs_card_upper hu hv huv) hle

/-- A lag from an even old mark to an odd center cannot be an old
positive difference. This is the load-bearing parity separation. -/
theorem even_marks_odd_center_unspent {A : Finset ℤ}
    (hEven : ∀ a∈A,a%2=0) {a y : ℤ} (ha : a∈A) (hy : y%2=1) :
    ((a-y).natAbs:ℤ)∉reverseDifferences A := by
  intro hd
  obtain ⟨⟨u,v⟩,huv,he⟩ := mem_image.mp hd
  obtain ⟨hmem,_⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp hmem
  have hu' := hEven u hu
  have hv' := hEven v hv
  have ha' := hEven a ha
  have hsign : Signed (a-y) ((a-y).natAbs:ℤ) := Int.natAbs_eq_iff.mp rfl
  change u-v=((a-y).natAbs:ℤ) at he
  rcases hsign with hh|hh <;> omega

/-- On the parity-separated family all complementary pairs are admissible,
not merely all raw pairs. -/
theorem all_complements_admissible {A : Finset ℤ}
    (hprop : ∀ a∈A,a=2 ∨ a%4=0) (h0 : (0:ℤ)∈A) :
    admissiblePairs A 0 2 2=translationPairs A 0 2 2 := by
  ext ce
  constructor
  · exact fun h=>(mem_filter.mp h).1
  · intro hp
    obtain ⟨c,e⟩ := ce
    obtain ⟨hc,he,_,hc2,_,he2,_,_⟩ := mem_translationPairs.mp hp
    have hc4 : c%4=0 := (hprop c hc).resolve_left hc2
    have he4 : e%4=0 := (hprop e he).resolve_left he2
    have hEven : ∀ a∈A,a%2=0 := by
      intro a ha
      rcases hprop a ha with h|h <;> omega
    have hy : centerOf 2 (c,e)%2=1 := by unfold centerOf; omega
    refine mem_filter.mpr ⟨hp,?_⟩
    change ∀ p∈candidateLags 0 c e (centerOf 2 (c,e)), (p:ℤ)∉reverseDifferences A
    intro p hp
    simp only [candidateLags,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl
    · exact even_marks_odd_center_unspent hEven h0 hy
    · exact even_marks_odd_center_unspent hEven hc hy
    · exact even_marks_odd_center_unspent hEven he hy

/-- Sharp for every cardinality: the previously certified universal cap
choose(|A|-2,2) on the saturated globally-unspent translation fiber is
attained with a fixed displacement of two. -/
theorem unspent_translation_fiber_sharp (n : ℕ) :
    ∃ A : Finset ℤ, A.card=n+2 ∧ Sidon (fun m=>m∈A) ∧
      (0:ℤ)∈A ∧ (2:ℤ)∈A ∧ (unspentSaturatedCenters A 0 2 2).card=n.choose 2 := by
  obtain ⟨A,hcard,hS,h0,h2,hprop⟩ := even_fiber_sidon n
  have hprop' : ∀ a∈A,a=2 ∨ a%4=0 := fun a ha=>(hprop a ha).2
  have hpar : ∀ c∈(A.erase 0).erase 2, ∀ e∈(A.erase 0).erase 2, (c+e-2)%2=0 := by
    intro c hc e he
    have hc4 := (hprop' c (mem_erase.mp (mem_erase.mp hc).2).2).resolve_left (mem_erase.mp hc).1
    have he4 := (hprop' e (mem_erase.mp (mem_erase.mp he).2).2).resolve_left (mem_erase.mp he).1
    omega
  refine ⟨A,hcard,hS,h0,h2,?_⟩
  rw [unspentSaturatedCenters_card hS,all_complements_admissible hprop' h0,
    translationPairs_card_eq_choose_of_parity h0 h2 (by decide : (0:ℤ)≠2) hpar,hcard]
  simp

#print axioms sidon_insert_far
#print axioms even_fiber_sidon
#print axioms translationPairs_card_eq_choose_of_parity
#print axioms even_marks_odd_center_unspent
#print axioms all_complements_admissible
#print axioms unspent_translation_fiber_sharp

end SidonLagSplit
