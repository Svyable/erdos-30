import RenewalBridge
import WrapRepair

/-! Actual common-repair obstruction at the renewal half-window. -/
namespace WrapRepairRenewal
open Erdos30.WrapRank Erdos30.WrapRepair

/-- Small common repair of the virtual endpoint translates would
force the conditional 0.94 coefficient, via actual missing distances.
The small-repair premise is NOT proved for all near-extremal sets. -/
theorem sidon_094_of_common_repair {N : ℕ} (hN : 10^7≤N)
    (A B X Y : Finset ℕ) (a b m : ℕ)
    (hA : A⊆Finset.Icc 1 N) (hS : IsSidon (A:Set ℕ))
    (hm : 2≤m) (hXc : X.card=m) (hYc : Y.card=m)
    (hBA : B⊆A) (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b) (hab : a≤b)
    (hsep : ∀ x∈X,∀ y∈Y,x<y)
    (hwidth : ∀ x∈X,∀ y∈Y,x-a+(b-y)≤
      Nat.floor (Real.sqrt 2*(N:ℝ)^(3/4:ℝ))/2)
    (hfresh : ∀ x∈X,x+(b-a)∉A)
    (hnew : ∀ x∈X,IsSidon (insert (x+(b-a)) B : Set ℕ))
    (hcap : 16*(m:ℝ)*((A\B).card:ℝ)+
      ((N:ℝ)^(4⁻¹:ℝ))^2/25+(m:ℝ)+18 ≤ (m:ℝ)^2) :
    (A.card:ℝ)≤Real.sqrt (N:ℝ)+(47/50:ℝ)*(N:ℝ)^(4⁻¹:ℝ)+3 := by
  have h1 := external_repair_bill A B X Y a b hBA hY hS ha hb hab hfresh hnew
  rw [hXc] at h1
  have h2 : ((externalOwned A (leftOffsets X a) (rightOffsets Y b)).card:ℝ) ≤
      4*(m:ℝ)*((A\B).card:ℝ) := by exact_mod_cast h1
  apply WrapRenewalBridge.sidon_094_of_external_cap hN A X Y a b m hA hS hm hXc hYc hX hY ha hb hsep hwidth
  linarith only [hcap,h2]

end WrapRepairRenewal
#print axioms WrapRepairRenewal.sidon_094_of_common_repair
