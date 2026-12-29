import WrapRank
import InsertionRepair

/-! Actual wrapped slots as virtual fresh-mark conflict targets. -/
namespace Erdos30.WrapRepair
open Finset
open Erdos30.WrapRank Erdos30.InsertionRepair

def rowSlots (A Y : Finset ℕ) (a b x : ℕ) : Finset ℕ :=
  (orderedConflicts A Y (x+(b-a))).image fun p=>x-a+(b-p.2.2)

theorem external_slots_cover (A X Y : Finset ℕ) (a b : ℕ)
    (hY : Y⊆A) (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b) (hab : a≤b) :
    externalOwned A (leftOffsets X a) (rightOffsets Y b) ⊆
      X.biUnion (rowSlots A Y a b) := by
  intro d hd
  obtain ⟨hu,hdA⟩ := mem_inter.mp hd
  have hcross := (mem_sdiff.mp hu).1
  obtain ⟨⟨l,r⟩,hp,he⟩ := mem_image.mp hcross
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  obtain ⟨x,hx,hxl⟩ := mem_image.mp hl
  obtain ⟨y,hy,hyr⟩ := mem_image.mp hr
  have he' : x-a+(b-y)=d := by
    change l+r=d at he
    rw [hxl,hyr]
    exact he
  obtain ⟨p,hpA,q,hqA,hlt,hgap⟩ := diff_owner hdA
  have hax := ha x hx
  have hyb := hb y hy
  have heq : x+(b-a)+p=q+y := by omega
  exact mem_biUnion.mpr ⟨x,hx,mem_image.mpr
    ⟨(p,(q,y)),mem_filter.mpr ⟨mem_product.mpr
      ⟨hpA,mem_product.mpr ⟨hqA,mem_inter.mpr ⟨hY hy,hy⟩⟩⟩,heq⟩,he'⟩⟩

end Erdos30.WrapRepair

namespace Erdos30.WrapRepair
open Finset
open Erdos30.WrapRank Erdos30.InsertionRepair

/-- Every externally realized wrapped slot is a conflict for a virtual
left translate. A common deletion set that repairs all translates
individually has to pay for the whole slot family. -/
theorem external_repair_bill (A B X Y : Finset ℕ) (a b : ℕ)
    (hBA : B⊆A) (hY : Y⊆A) (hS : IsSidon (A:Set ℕ))
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b) (hab : a≤b)
    (hfresh : ∀ x∈X,x+(b-a)∉A)
    (hnew : ∀ x∈X,IsSidon (insert (x+(b-a)) B : Set ℕ)) :
    (externalOwned A (leftOffsets X a) (rightOffsets Y b)).card≤
      4*X.card*(A\B).card := by
  calc
    _≤(X.biUnion (rowSlots A Y a b)).card :=
      card_le_card (external_slots_cover A X Y a b hY ha hb hab)
    _≤∑ x∈X,(rowSlots A Y a b x).card := card_biUnion_le
    _≤∑ _x∈X,4*(A\B).card := by
      apply sum_le_sum
      intro x hx
      exact card_image_le.trans (ordered_insertion_cost A B Y (x+(b-a)) hBA hS
        (hfresh x hx) (hnew x hx))
    _=_ := by simp; ring

/-- Combined actual finite owner bill: a small common repair
requires genuinely missing short distances. -/
theorem actual_wrap_repair_bill (A B X Y : Finset ℕ) (a b H m : ℕ)
    (hm : 2≤m) (hXc : X.card=m) (hYc : Y.card=m)
    (hS : IsSidon (A:Set ℕ)) (hBA : B⊆A) (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b) (hab : a≤b)
    (hsep : ∀ x∈X,∀ y∈Y,x<y)
    (hwidth : ∀ x∈X,∀ y∈Y,x-a+(b-y)≤H)
    (hfresh : ∀ x∈X,x+(b-a)∉A)
    (hnew : ∀ x∈X,IsSidon (insert (x+(b-a)) B : Set ℕ)) :
    m^2≤4*(earlyMissing A H).card+16*m*(A\B).card+m+18 := by
  have h1 := actual_bilateral_bill A X Y a b H m hm hXc hYc hS hX hY ha hb hsep hwidth
  have h2 := external_repair_bill A B X Y a b hBA hY hS ha hb hab hfresh hnew
  rw [hXc] at h2
  nlinarith

end Erdos30.WrapRepair
#print axioms Erdos30.WrapRepair.external_slots_cover
#print axioms Erdos30.WrapRepair.external_repair_bill
#print axioms Erdos30.WrapRepair.actual_wrap_repair_bill
