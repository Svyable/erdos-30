/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationSharp
-- Donor: the byte-identical #94 ReflectedRadix source at 5762f3bf.
import ReflectedRadix

namespace SidonLagSplit
open Finset ReflectedRepair
open scoped BigOperators

private def unitDigit {n : ℕ} (i : Fin n) : Fin n→ℤ := fun j=>if j=i then 1 else 0
private def radixMark {n : ℕ} (i : Fin n) : ℤ := 2*radix (unitDigit i)
private def radixSet (n : ℕ) : Finset ℤ := univ.image (@radixMark n)

private theorem unit_bounds {n : ℕ} (i j : Fin n) :
    0≤unitDigit i j ∧ unitDigit i j≤1 := by
  unfold unitDigit
  split <;> omega

private theorem radixMark_injective (n : ℕ) : Function.Injective (@radixMark n) := by
  intro i j he
  unfold radixMark at he
  have h := radix_eq_of_small_diff (unitDigit i) (unitDigit j) (fun k=>by
    have hi := unit_bounds i k
    have hj := unit_bounds j k
    exact abs_lt.mpr ⟨by omega,by omega⟩) (by omega)
  have hk := congrFun h i
  by_contra hn
  simp [unitDigit,hn] at hk

private theorem radixSet_sidon (n : ℕ) : Sidon (fun m=>m∈radixSet n) := by
  intro a b c d ha hb hc hd he
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  obtain ⟨k,_,rfl⟩ := mem_image.mp hc
  obtain ⟨l,_,rfl⟩ := mem_image.mp hd
  have hh : ∀ x, unitDigit i x+unitDigit j x=unitDigit k x+unitDigit l x := by
    have hz := radix_four_relation (unitDigit i) (unitDigit j) (unitDigit k) (unitDigit l)
      (fun x=>abs_le.mpr ⟨by have := unit_bounds i x; omega,(unit_bounds i x).2⟩)
      (fun x=>abs_le.mpr ⟨by have := unit_bounds j x; omega,(unit_bounds j x).2⟩)
      (fun x=>abs_le.mpr ⟨by have := unit_bounds k x; omega,(unit_bounds k x).2⟩)
      (fun x=>abs_le.mpr ⟨by have := unit_bounds l x; omega,(unit_bounds l x).2⟩)
      1 1 (-1) (-1) (by decide) (by decide) (by decide) (by decide)
      (by unfold radixMark at he; omega)
    intro x
    have := hz x
    omega
  have hleft : i=k ∨ i=l := by
    by_contra! h
    have hi := hh i
    have hj := unit_bounds j i
    simp [unitDigit,h.1,h.2] at hi
    unfold unitDigit at hj
    omega
  rcases hleft with rfl|rfl
  · left
    refine ⟨rfl,congrArg radixMark ?_⟩
    by_contra hn
    have hh' := hh j
    simp [unitDigit,hn] at hh'
  · right
    refine ⟨rfl,congrArg radixMark ?_⟩
    by_contra hn
    have hh' := hh j
    simp [unitDigit,hn] at hh'

private theorem four_radix_unspent {n : ℕ} (i j k l : Fin n)
    (hij : i≠j) (hik : i≠k) (hil : i≠l) :
    ((radix (unitDigit i)+radix (unitDigit j)-
      radix (unitDigit k)-radix (unitDigit l)).natAbs:ℤ)∉reverseDifferences (radixSet n) := by
  intro hd
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hd
  obtain ⟨hab,_⟩ := mem_filter.mp hab
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb
  let w : Fin n→ℤ := fun t=>unitDigit i t+unitDigit j t-unitDigit k t-unitDigit l t
  have hw : radix w=radix (unitDigit i)+radix (unitDigit j)-
      radix (unitDigit k)-radix (unitDigit l) := by
    simp only [radix,w,add_mul,sub_mul,sum_add_distrib,sum_sub_distrib]
  change radixMark x-radixMark y=((radix (unitDigit i)+radix (unitDigit j)-
    radix (unitDigit k)-radix (unitDigit l)).natAbs:ℤ) at he
  rw [←hw] at he
  have hs : Signed (radix w) ((radix w).natAbs:ℤ) := Int.natAbs_eq_iff.mp rfl
  have hbnd : ∀ t, -2≤w t ∧ w t≤2 := by
    intro t
    have h1 := unit_bounds i t
    have h2 := unit_bounds j t
    have h3 := unit_bounds k t
    have h4 := unit_bounds l t
    unfold w
    omega
  have hwi : w i=1 := by simp [w,unitDigit,hij,hik,hil]
  have hnot (a b : Fin n) (hh : radix w=radixMark a-radixMark b) : False := by
    let v : Fin n→ℤ := fun t=>2*(unitDigit a t-unitDigit b t)
    have hv : radix v=radixMark a-radixMark b := by
      unfold radixMark
      have hh' : radix v=2*(radix (unitDigit a)-radix (unitDigit b)) := by
        unfold radix v
        simp only [mul_assoc,sub_mul,←mul_sum,sum_sub_distrib]
      omega
    have h := radix_eq_of_small_diff w v (fun t=>by
      have h1 := hbnd t
      have h2 := unit_bounds a t
      have h3 := unit_bounds b t
      unfold v
      exact abs_lt.mpr ⟨by omega,by omega⟩) (hh.trans hv.symm)
    have hi := congrFun h i
    change w i=2*(unitDigit a i-unitDigit b i) at hi
    omega
  rcases hs with hs|hs
  · exact hnot x y (by omega)
  · exact hnot y x (by omega)

/-- All displacements simultaneously attain the sharp complementary-pair
fiber cap on the doubled free radix, not only one designated owner. -/
theorem simultaneous_translation_fibers_sharp (n : ℕ) :
    ∃ A : Finset ℤ, A.card=n ∧ Sidon (fun m=>m∈A) ∧
      ∀ u∈A,∀ v∈A,u<v →
      (unspentSaturatedCenters A u v (v-u)).card=(n-2).choose 2 := by
  let A := radixSet n
  have hcard : A.card=n := by
    unfold A radixSet
    rw [card_image_of_injective _ (radixMark_injective n)]
    simp
  have hS := radixSet_sidon n
  have hEven : ∀ a∈A,a%2=0 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    unfold radixMark
    omega
  refine ⟨A,hcard,hS,?_⟩
  intro u hu v hv huv
  have hpar : ∀ c∈(A.erase u).erase v,∀ e∈(A.erase u).erase v,(c+e-(v-u))%2=0 := by
    intro c hc e he
    have hc2 := hEven c (mem_erase.mp (mem_erase.mp hc).2).2
    have he2 := hEven e (mem_erase.mp (mem_erase.mp he).2).2
    have hu2 := hEven u hu
    have hv2 := hEven v hv
    omega
  have hadm : admissiblePairs A u v (v-u)=translationPairs A u v (v-u) := by
    ext ce
    constructor
    · exact fun h=>(mem_filter.mp h).1
    · intro hp
      obtain ⟨c,e⟩ := ce
      obtain ⟨hc,he,hcu,hcv,heu,hev,hce,hparity⟩ := mem_translationPairs.mp hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      obtain ⟨k,_,rfl⟩ := mem_image.mp hc
      obtain ⟨l,_,rfl⟩ := mem_image.mp he
      have hij : i≠j := fun h=>by subst j; omega
      have hik : i≠k := fun h=>hcu (congrArg radixMark h.symm)
      have hil : i≠l := fun h=>heu (congrArg radixMark h.symm)
      have hjk : j≠k := fun h=>hcv (congrArg radixMark h.symm)
      have hjl : j≠l := fun h=>hev (congrArg radixMark h.symm)
      have hkl : k≠l := fun h=>by subst l; omega
      have hy : centerOf (radixMark j-radixMark i) (radixMark k,radixMark l)=
          radix (unitDigit k)+radix (unitDigit l)-radix (unitDigit j)+radix (unitDigit i) := by
        unfold centerOf radixMark
        omega
      refine mem_filter.mpr ⟨hp,?_⟩
      change ∀ p∈candidateLags (radixMark i) (radixMark k) (radixMark l)
        (centerOf (radixMark j-radixMark i) (radixMark k,radixMark l)),(p:ℤ)∉reverseDifferences A
      intro p hp'
      simp only [candidateLags,mem_insert,mem_singleton] at hp'
      rcases hp' with rfl|rfl|rfl
      · rw [hy]
        have hh : radixMark i-(radix (unitDigit k)+radix (unitDigit l)-
            radix (unitDigit j)+radix (unitDigit i))=
            radix (unitDigit i)+radix (unitDigit j)-radix (unitDigit k)-radix (unitDigit l) := by
          unfold radixMark
          omega
        rw [hh]
        exact four_radix_unspent i j k l hij hik hil
      · rw [hy]
        have hh : radixMark k-(radix (unitDigit k)+radix (unitDigit l)-
            radix (unitDigit j)+radix (unitDigit i))=
            radix (unitDigit k)+radix (unitDigit j)-radix (unitDigit l)-radix (unitDigit i) := by
          unfold radixMark
          omega
        rw [hh]
        exact four_radix_unspent k j l i hjk.symm hkl hik.symm
      · rw [hy]
        have hh : radixMark l-(radix (unitDigit k)+radix (unitDigit l)-
            radix (unitDigit j)+radix (unitDigit i))=
            radix (unitDigit l)+radix (unitDigit j)-radix (unitDigit k)-radix (unitDigit i) := by
          unfold radixMark
          omega
        rw [hh]
        exact four_radix_unspent l j k i hjl.symm hkl.symm hil.symm
  rw [unspentSaturatedCenters_card hS,hadm,
    translationPairs_card_eq_choose_of_parity hu hv (ne_of_lt huv) hpar,hcard]

#print axioms simultaneous_translation_fibers_sharp

end SidonLagSplit
