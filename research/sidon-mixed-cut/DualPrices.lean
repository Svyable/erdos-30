import MixedCut

set_option warningAsError true
set_option autoImplicit false

namespace SidonMechanism.MixedCut

open scoped BigOperators

/-- Exact anchor count in sum-lag coordinates. Unlike the earlier
sumCap with a common minimal lag, this retains the individual lag. -/
theorem anchorMultiplicity_eq_sumCap (S : Finset ℤ) (W : ℕ) (x y : ℤ) :
    anchorMultiplicity S W x y = sumCap S W (y-x) (x+y) := by
  unfold anchorMultiplicity sumCap
  congr 1
  ext t
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨ht,hx,hy⟩
    exact ⟨ht,by omega,by omega⟩
  · rintro ⟨ht,hx,hy⟩
    exact ⟨ht,by omega,by omega⟩

/-- A scaled integer dual certificate for the actual weighted matching
between unspent positive lags and unused sums. Prices may split a
single edge charge between its two coordinates. Positive scale encodes
rational prices without rounding individual edge weights. -/
def FeasiblePrices (S M D T : Finset ℤ) (W : ℕ) (lo hi : ℤ)
    (q : ℕ) (u v : ℤ → ℕ) : Prop :=
  0 < q ∧ ∀ d ∈ D, ∀ s ∈ T, compatible M lo hi d s = true →
    q * sumCap S W d s ≤ u d + v s

def priceBudget (D T : Finset ℤ) (u v : ℤ → ℕ) : ℕ :=
  (∑ d ∈ D, u d) + ∑ s ∈ T, v s

/-- General weak duality on the same finite edge set, using injectivity
of each owner coordinate independently. No matching existence theorem
or linear programming solver is trusted. -/
theorem two_price_bound {α β γ : Type*} [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] (P : Finset α) (D : Finset β) (T : Finset γ)
    (f : α → β) (g : α → γ) (w : α → ℕ) (u : β → ℕ) (v : γ → ℕ)
    (q : ℕ) (hf : Set.InjOn f ↑P) (hg : Set.InjOn g ↑P)
    (hD : ∀ p ∈ P, f p ∈ D) (hT : ∀ p ∈ P, g p ∈ T)
    (hc : ∀ p ∈ P, q*w p ≤ u (f p)+v (g p)) :
    q*(∑ p ∈ P,w p) ≤ (∑ d ∈ D,u d)+∑ s ∈ T,v s := by
  have hsubD : P.image f ⊆ D := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hD p hp
  have hsubT : P.image g ⊆ T := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hT p hp
  calc
    _ = ∑ p ∈ P,q*w p := by rw [Finset.mul_sum]
    _ ≤ ∑ p ∈ P,(u (f p)+v (g p)) := Finset.sum_le_sum hc
    _ = (∑ d ∈ P.image f,u d)+∑ s ∈ P.image g,v s := by
      rw [Finset.sum_add_distrib,Finset.sum_image hf,Finset.sum_image hg]
    _ ≤ _ := Nat.add_le_add (Finset.sum_le_sum_of_subset hsubD)
      (Finset.sum_le_sum_of_subset hsubT)

/-- Exact compatible coordinates on the actual middle-touching pair.
In particular the parity restriction and the diagonal exclusion are
not relaxed by switching to the price formulation. -/
theorem middle_coordinates {A M : Finset ℤ} {W : ℕ} {lo hi : ℤ}
    (hA : IsSidonDiff A) (hbox : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi)
    {p : ℤ × ℤ} (hp : p ∈ middlePairs A M W) :
    p.1+p.2 ∈ sumInventory A lo hi ∧
    compatible M lo hi (p.2-p.1) (p.1+p.2) = true := by
  obtain ⟨hx,hy,hlt,_,hm⟩ := mem_middlePairs.mp hp
  have hxbox := hbox p.1 hx
  have hybox := hbox p.2 hy
  constructor
  · exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      sum_not_doubled hA hx hy hlt⟩
  · simp only [compatible,decide_eq_true_eq]
    refine ⟨by omega,by omega,by omega,?_⟩
    rcases hm with hm | hm
    · exact Or.inl (Finset.mem_image.mpr ⟨p.1,hm,by omega⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨p.2,hm,by omega⟩)

/-- Sound scaled upper bound on the exact corrected Joint2 statistic.
The next research obligation is to construct low-cost feasible prices
uniformly from the profile, not merely solve individual finite LPs. -/
theorem middleCount_le_priceBudget {A S L R M : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ)
    (lo hi : ℤ) (hbox : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi)
    (q : ℕ) (u v : ℤ → ℕ)
    (hprice : FeasiblePrices S M (Finset.Icc 1 (W:ℤ) \ spentDiffs L R W)
      (sumInventory A lo hi) W lo hi q u v) :
    q*middleCount A S M W ≤ priceBudget
      (Finset.Icc 1 (W:ℤ) \ spentDiffs L R W) (sumInventory A lo hi) u v := by
  unfold middleCount priceBudget
  apply two_price_bound (middlePairs A M W)
    (Finset.Icc 1 (W:ℤ) \ spentDiffs L R W) (sumInventory A lo hi)
    (fun p => p.2-p.1) (fun p => p.1+p.2)
    (fun p => anchorMultiplicity S W p.1 p.2) u v q
  · exact (lag_injOn_shortPairs hA W).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  · exact middle_sum_inj hA
  · intro p hp
    exact lag_mem_of_middle hA hL hR hLM hRM hp
  · intro p hp
    exact (middle_coordinates hA hbox hp).1
  · intro p hp
    rw [anchorMultiplicity_eq_sumCap]
    obtain ⟨hs,hcompat⟩ := middle_coordinates hA hbox hp
    exact hprice.2 _ (lag_mem_of_middle hA hL hR hLM hRM hp) _ hs hcompat

/-- Genuine finite control: the same actual example as PR56 admits
a tight split-price certificate. The lag 2 edge pays half from its
lag and half from its sum. Scale 2 makes the certificate integral. -/
theorem split_price_control :
    let A : Finset ℤ := {0,1,3}
    let S : Finset ℤ := {0}
    let M : Finset ℤ := {1}
    let D : Finset ℤ := {1,2,3}
    let T := sumInventory A 0 3
    let u : ℤ → ℕ := fun d => if d=1 then 2 else if d=2 then 1 else 0
    let v : ℤ → ℕ := fun s => if s=4 then 1 else 0
    FeasiblePrices S M D T 3 0 3 2 u v ∧
      2*middleCount A S M 3 = priceBudget D T u v := by
  unfold FeasiblePrices
  decide

#print axioms anchorMultiplicity_eq_sumCap
#print axioms two_price_bound
#print axioms middle_coordinates
#print axioms middleCount_le_priceBudget
#print axioms split_price_control

end SidonMechanism.MixedCut
