import Mechanism

set_option warningAsError true

/-! Mixed sum/lag cover for the actual corrected Joint2 statistic.
No claim about uniform profile demand is made. -/

namespace SidonMechanism.MixedCut
open scoped BigOperators

private theorem injective_charge_bound {α β : Type*}
    [DecidableEq α] [DecidableEq β]
    (P : Finset α) (D : Finset β) (f : α → β)
    (w : α → ℕ) (c : β → ℕ) (hi : Set.InjOn f ↑P)
    (hm : ∀ p ∈ P, f p ∈ D) (hw : ∀ p ∈ P, w p ≤ c (f p)) :
    (∑ p ∈ P, w p) ≤ ∑ z ∈ D, c z := by
  have hs : P.image f ⊆ D := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hz
    exact hm p hp
  calc
    (∑ p ∈ P, w p) ≤ ∑ p ∈ P, c (f p) := Finset.sum_le_sum hw
    _ = ∑ z ∈ P.image f, c z := (Finset.sum_image hi).symm
    _ ≤ ∑ z ∈ D, c z := Finset.sum_le_sum_of_subset hs

/-- A mixed cut pays one axis for the complement of U and the second
axis for U. No multiplicity bound on shared endpoints is required. -/
theorem mixed_charge_bound {α β γ : Type*}
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (P : Finset α) (D U : Finset β) (V : Finset γ)
    (f : α → β) (g : α → γ) (w : α → ℕ)
    (c : β → ℕ) (e : γ → ℕ)
    (hf : Set.InjOn f ↑P) (hg : Set.InjOn g ↑P)
    (hd : ∀ p ∈ P, f p ∈ D)
    (hc : ∀ p ∈ P, w p ≤ c (f p))
    (hv : ∀ p ∈ P, f p ∈ U → g p ∈ V)
    (he : ∀ p ∈ P, f p ∈ U → w p ≤ e (g p)) :
    (∑ p ∈ P, w p) ≤ (∑ d ∈ D \ U, c d) + ∑ s ∈ V, e s := by
  let P₁ := P.filter fun p => f p ∈ U
  let P₂ := P.filter fun p => f p ∉ U
  have h₁ : (∑ p ∈ P₁, w p) ≤ ∑ s ∈ V, e s := by
    apply injective_charge_bound P₁ V g w e
    · exact hg.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    · intro p hp
      obtain ⟨hpP,hpU⟩ := Finset.mem_filter.mp hp
      exact hv p hpP hpU
    · intro p hp
      obtain ⟨hpP,hpU⟩ := Finset.mem_filter.mp hp
      exact he p hpP hpU
  have h₂ : (∑ p ∈ P₂, w p) ≤ ∑ d ∈ D \ U, c d := by
    apply injective_charge_bound P₂ (D \ U) f w c
    · exact hf.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    · intro p hp
      obtain ⟨hpP,hpU⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hd p hpP,hpU⟩
    · intro p hp
      exact hc p (Finset.mem_filter.mp hp).1
  have hsplit : (∑ p ∈ P₁, w p) + (∑ p ∈ P₂, w p) = ∑ p ∈ P, w p :=
    Finset.sum_filter_add_sum_filter_not P (fun p => f p ∈ U) w
  omega

/-- The sum coordinate is injective on actual middle-touching short pairs,
using the repaired nonvacuous parent hypothesis. -/
theorem middle_sum_inj {A M : Finset ℤ} {W : ℕ} (hA : IsSidonDiff A) :
    Set.InjOn (fun p : ℤ × ℤ => p.1+p.2) ↑(middlePairs A M W) := by
  intro p hp q hq hsum
  change p.1+p.2 = q.1+q.2 at hsum
  rw [Finset.mem_coe, mem_middlePairs] at hp hq
  rcases hA p.2 hp.2.1 q.1 hq.1 q.2 hq.2.1 p.1 hp.1
      (by omega : p.2-q.1=q.2-p.1) with h | h
  · exact Prod.ext h.2.symm h.1
  · have hp' := hp.2.2.1
    have hq' := hq.2.2.1
    omega

def doubled (M : Finset ℤ) : Finset ℤ := M.image fun x => 2*x

/-- A genuine increasing pair cannot occupy a diagonal sum slot. -/
theorem sum_not_doubled {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    x+y ∉ doubled A := by
  intro h
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp h
  rcases hA y hy z hz z hz x hx (by omega : y-z=z-x) with h | h <;> omega

/-- A long-lag pair at sum s is contained only in these anchored windows.
Unlike maxMult, this bound depends on sum location. -/
def sumCap (S : Finset ℤ) (W : ℕ) (r s : ℤ) : ℕ :=
  (S.filter fun t => 2*t+r ≤ s ∧ s+r ≤ 2*(t+(W:ℤ))).card

theorem anchorMultiplicity_le_sumCap (S : Finset ℤ) (W : ℕ)
    (x y r : ℤ) (hr : r ≤ y-x) :
    anchorMultiplicity S W x y ≤ sumCap S W r (x+y) := by
  unfold anchorMultiplicity sumCap
  apply Finset.card_le_card
  intro t ht
  obtain ⟨htS,htx,hyt⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨htS,by omega,by omega⟩

/-- Reserve the diagonal slots, and retain only possible sums in the box. -/
def sumInventory (A : Finset ℤ) (lo hi : ℤ) : Finset ℤ :=
  Finset.Icc (2*lo+1) (2*hi-1) \ doubled A

/-- A sum and lag determine the doubled endpoints. Retain the actual
middle-touch condition, but not membership of the other endpoint in A. -/
def compatible (M : Finset ℤ) (lo hi d s : ℤ) : Bool :=
  decide ((s-d)%2=0 ∧ 2*lo ≤ s-d ∧ s+d ≤ 2*hi ∧
    (s-d ∈ doubled M ∨ s+d ∈ doubled M))

def sumNeighborhood (M T U : Finset ℤ) (lo hi : ℤ) : Finset ℤ :=
  T.filter fun s => (U.filter fun d => compatible M lo hi d s = true).Nonempty

/-- Direct adapter on PR48's actual middlePairs; no free owner map. -/
theorem middle_sum_mem_neighborhood {A M U : Finset ℤ} {W : ℕ}
    {p : ℤ × ℤ} {lo hi : ℤ} (hA : IsSidonDiff A)
    (hbox : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi)
    (hp : p ∈ middlePairs A M W) (hU : p.2-p.1 ∈ U) :
    p.1+p.2 ∈ sumNeighborhood M (sumInventory A lo hi) U lo hi := by
  obtain ⟨hx,hy,hlt,_hshort,hm⟩ := mem_middlePairs.mp hp
  have hxbox := hbox p.1 hx
  have hybox := hbox p.2 hy
  refine Finset.mem_filter.mpr ⟨?_, ?_⟩
  · apply Finset.mem_sdiff.mpr
    exact ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      sum_not_doubled hA hx hy hlt⟩
  · refine ⟨p.2-p.1, Finset.mem_filter.mpr ⟨hU,?_⟩⟩
    simp only [compatible, decide_eq_true_eq]
    refine ⟨by omega,by omega,by omega,?_⟩
    rcases hm with hm | hm
    · exact Or.inl (Finset.mem_image.mpr ⟨p.1,hm,by omega⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨p.2,hm,by omega⟩)

/-- Mixed budget using the original unspent lag inventory and a new
location-sensitive sum inventory. Taking U empty recovers sharpBudget. -/
def mixedBudget (A S L R M U : Finset ℤ) (W : ℕ) (lo hi r : ℤ) : ℕ :=
  (∑ d ∈ (Finset.Icc 1 (W:ℤ) \ spentDiffs L R W) \ U, maxMult S W d) +
    ∑ s ∈ sumNeighborhood M (sumInventory A lo hi) U lo hi, sumCap S W r s

theorem middleCount_le_mixedBudget {A S L R M : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ)
    (U : Finset ℤ) (lo hi r : ℤ)
    (hbox : ∀ x ∈ A, lo ≤ x ∧ x ≤ hi) (hr : ∀ d ∈ U, r ≤ d) :
    middleCount A S M W ≤ mixedBudget A S L R M U W lo hi r := by
  unfold middleCount mixedBudget
  apply mixed_charge_bound (middlePairs A M W)
    (Finset.Icc 1 (W:ℤ) \ spentDiffs L R W) U
    (sumNeighborhood M (sumInventory A lo hi) U lo hi)
    (fun p => p.2-p.1) (fun p => p.1+p.2)
    (fun p => anchorMultiplicity S W p.1 p.2) (maxMult S W) (sumCap S W r)
  · exact (lag_injOn_shortPairs hA W).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  · exact middle_sum_inj hA
  · intro p hp
    exact lag_mem_of_middle hA hL hR hLM hRM hp
  · intro p _
    exact anchorMultiplicity_le_maxMult S W p.1 p.2
  · intro p hp hU
    exact middle_sum_mem_neighborhood hA hbox hp hU
  · intro p _ hU
    exact anchorMultiplicity_le_sumCap S W p.1 p.2 r (hr _ hU)

theorem empty_cut_eq_sharp (A S L R M : Finset ℤ) (W : ℕ) (lo hi r : ℤ) :
    mixedBudget A S L R M ∅ W lo hi r = sharpBudget S L R W := by
  simp [mixedBudget,sharpBudget,sumNeighborhood]

/-- Exact genuine strict improvement: A={0,1,3}, endpoint anchors {0},
W=3, M={1}. Lag budget 3, mixed budget 2, actual middle count 2. -/
theorem strict_actual_control :
    middleCount ({0,1,3} : Finset ℤ) {0} {1} 3 = 2 ∧
    sharpBudget ({0} : Finset ℤ) {0} {3} 3 = 3 ∧
    mixedBudget ({0,1,3} : Finset ℤ) {0} {0} {3} {1} {2,3} 3 0 3 2 = 2 := by
  decide

/-- A non-Sidon progression has two increasing owners of the same lag.
The actual hypothesis, rather than only the box condition, is essential. -/
theorem progression_falsifier :
    ¬ IsSidonDiff ({0,1,2} : Finset ℤ) := by
  intro h
  rcases h 1 (by decide) 0 (by decide) 2 (by decide) 1 (by decide)
      (by decide) with h' | h' <;> omega

#print axioms mixed_charge_bound
#print axioms middle_sum_inj
#print axioms sum_not_doubled
#print axioms anchorMultiplicity_le_sumCap
#print axioms middle_sum_mem_neighborhood
#print axioms middleCount_le_mixedBudget
#print axioms empty_cut_eq_sharp
#print axioms strict_actual_control
#print axioms progression_falsifier

end SidonMechanism.MixedCut
