import Certificate
import WrapRank

/-!
Exact glue between the actual cross-endpoint rank obstruction and the
pinned donor's 0.94 missing-distance certificate.
-/
namespace WrapRenewalBridge
open Finset
open Erdos30.WrapRank

theorem realizedShort_iff (A : Finset ℕ) (M d : ℕ) :
    d∈SidonUpperBound.realizedShort A M ↔ d∈posDiffs A ∧ d≤M := by
  constructor
  · intro hd
    obtain ⟨p,hp,he⟩ := mem_image.mp hd
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    exact ⟨mem_image.mpr ⟨p,hp,he⟩,by rw [←he];exact hle⟩
  · rintro ⟨hd,hle⟩
    obtain ⟨p,hp,he⟩ := mem_image.mp hd
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by rw [he];exact hle⟩,he⟩

theorem earlyMissing_eq (A : Finset ℕ) (M : ℕ) :
    Erdos30.WrapRank.earlyMissing A (M/2)=RenewalDeficitPort.earlyMissing A M := by
  ext d
  simp only [Erdos30.WrapRank.earlyMissing,RenewalDeficitPort.earlyMissing,
    SidonUpperBound.missingShort,mem_inter,mem_sdiff,mem_Icc,realizedShort_iff]
  constructor
  · rintro ⟨⟨h1,h2⟩,hn⟩
    exact ⟨⟨⟨h1,by omega⟩,fun hc=>hn hc.1⟩,h1,h2⟩
  · rintro ⟨⟨h1,hn⟩,h2,h3⟩
    exact ⟨⟨h2,h3⟩,fun hp=>hn ⟨hp,h1.2⟩⟩

/-- The only way to beat 0.94 + the additive constant while containing
two balanced short endpoint clusters is to pay a definite external
owner bill. The width assumption is on actual wrapped endpoint sums. -/
theorem counterexample_external_bill {N : ℕ} (hN : 10^7≤N)
    (A X Y : Finset ℕ) (a b m : ℕ)
    (hA : A⊆Finset.Icc 1 N) (hS : IsSidon (A:Set ℕ))
    (hm : 2≤m) (hXc : X.card=m) (hYc : Y.card=m)
    (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b)
    (hsep : ∀ x∈X,∀ y∈Y,x<y)
    (hwidth : ∀ x∈X,∀ y∈Y,x-a+(b-y)≤
      Nat.floor (Real.sqrt 2*(N:ℝ)^(3/4:ℝ))/2)
    (hlarge : Real.sqrt (N:ℝ)+(47/50:ℝ)*(N:ℝ)^(4⁻¹:ℝ)+3<(A.card:ℝ)) :
    let q : ℝ := (N:ℝ)^(4⁻¹:ℝ)
    (m:ℝ)^2 < 4*((externalOwned A (leftOffsets X a) (rightOffsets Y b)).card:ℝ)+
      q^2/25+(m:ℝ)+18 := by
  intro q
  let M := Nat.floor (Real.sqrt 2*(N:ℝ)^(3/4:ℝ))
  have hbill := actual_bilateral_bill A X Y a b (M/2) m hm hXc hYc hS hX hY ha hb hsep hwidth
  rw [earlyMissing_eq] at hbill
  have hmiss := RenewalDeficitPort.leapfrog_obstruction hN hA hS hlarge
  change ((RenewalDeficitPort.earlyMissing A M).card:ℝ)<q^2/100 at hmiss
  have hbillR : (m:ℝ)^2 ≤ 4*(((RenewalDeficitPort.earlyMissing A M).card:ℝ)+
      ((externalOwned A (leftOffsets X a) (rightOffsets Y b)).card:ℝ))+(m:ℝ)+18 := by
    exact_mod_cast hbill
  linarith

/-- A directly checkable sufficient criterion for the improved bound.
No hidden profile or uniformity hypotheses are introduced. -/
theorem sidon_094_of_external_cap {N : ℕ} (hN : 10^7≤N)
    (A X Y : Finset ℕ) (a b m : ℕ)
    (hA : A⊆Finset.Icc 1 N) (hS : IsSidon (A:Set ℕ))
    (hm : 2≤m) (hXc : X.card=m) (hYc : Y.card=m)
    (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b)
    (hsep : ∀ x∈X,∀ y∈Y,x<y)
    (hwidth : ∀ x∈X,∀ y∈Y,x-a+(b-y)≤
      Nat.floor (Real.sqrt 2*(N:ℝ)^(3/4:ℝ))/2)
    (hcap : 4*((externalOwned A (leftOffsets X a) (rightOffsets Y b)).card:ℝ)+
      ((N:ℝ)^(4⁻¹:ℝ))^2/25+(m:ℝ)+18 ≤ (m:ℝ)^2) :
    (A.card:ℝ)≤Real.sqrt (N:ℝ)+(47/50:ℝ)*(N:ℝ)^(4⁻¹:ℝ)+3 := by
  by_contra! h
  have hbgt := counterexample_external_bill hN A X Y a b m hA hS hm hXc hYc hX hY ha hb hsep hwidth h
  exact (not_lt_of_ge hcap) hbgt

#print axioms WrapRenewalBridge.realizedShort_iff
#print axioms WrapRenewalBridge.earlyMissing_eq
#print axioms WrapRenewalBridge.counterexample_external_bill
#print axioms WrapRenewalBridge.sidon_094_of_external_cap
end WrapRenewalBridge
