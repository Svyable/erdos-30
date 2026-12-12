import Erdos30
import Mathlib.Tactic

/-! Conditional uniform ceiling-breaking reduction. The exact Sidon domain
is the existing repository API. The analytic Fang adapter, moment gap,
and inverse-completeness adapter are explicit propositions, not axioms. -/

namespace Erdos30.CeilingGap

noncomputable def ceiling : ℝ := 2 * Real.sqrt 2 / 3
noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
noncomputable def score (N : ℕ) (A : Finset ℕ) : ℝ :=
  ((A.card : ℝ) - Real.sqrt N) / scale N

def Admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ)

/-- A positive difference is missing when no ordered pair realizes it. -/
def missing (A : Finset ℕ) (d : ℕ) : Prop :=
  0 < d ∧ ¬ ∃ a ∈ A, ∃ b ∈ A, b = a + d

/-- Exact first-half missing-square statistic. The cutoff N+|A| includes
enough missing positive differences for every admissible set: all d≥N
are missing when N>0. The rank filter selects the first floor(|A|/2). -/
noncomputable def missingSquare (N : ℕ) (A : Finset ℕ) : ℕ := by
  classical
  exact ∑ d ∈ (Finset.Icc 1 (N + A.card)).filter
      (fun d => missing A d ∧
        ((Finset.Icc 1 d).filter (missing A)).card ≤ A.card / 2), d^2

noncomputable def moment (N : ℕ) (A : Finset ℕ) : ℝ :=
  (missingSquare N A : ℝ) / (N : ℝ)^2

/-- Normalized, polynomial form of the proposed Fang adapter. For every
fixed tolerance eta the error must eventually be below eta, uniformly
on the actual Sidon domain. This is NOT claimed proved in this file. -/
def AnalyticAdapter : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    Admissible N A →
      27 * (max 0 (score N A - η))^4 ≤ 256 * moment N A

/-- The profile class must have a genuine uniform gap in the transferred
moment. A bound in a different normalization is not this hypothesis. -/
def ProfileGap {Profile : Type*} (valid : Profile → Prop)
    (profileMoment : Profile → ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ p, valid p → profileMoment p ≤ 1/12 - δ

/-- Quantitative inverse completeness: every sufficiently large near-ceiling
Sidon instance admits an actual valid profile whose moment dominates its
moment up to eta. This explicitly requires moment preservation, not just
weak convergence or membership in a relaxed class. -/
def InverseComplete {Profile : Type*} (valid : Profile → Prop)
    (profileMoment : Profile → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    Admissible N A → ceiling - η < score N A →
      ∃ p, valid p ∧ moment N A ≤ profileMoment p + η

/-- The pinned uniform coefficient improvement, not a grid improvement. -/
def Target : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    Admissible N A →
      (A.card : ℝ) ≤ Real.sqrt N + (ceiling - ε) * scale N

theorem ceiling_pos : 0 < ceiling := by
  unfold ceiling
  positivity

theorem ceiling_fourth : 27 * ceiling^4 = 256 * (1/12 : ℝ) := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold ceiling
  calc
    27 * (2 * Real.sqrt 2 / 3)^4 = (16/3 : ℝ) * ((Real.sqrt 2)^2)^2 := by ring
    _ = _ := by rw [h]; norm_num

theorem missing_of_ge {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : Admissible N A) {d : ℕ} (hd : N ≤ d) : missing A d := by
  refine ⟨by omega, ?_⟩
  rintro ⟨a, ha, b, hb, eq⟩
  have ha' := Finset.mem_Icc.mp (hA.1 ha)
  have hb' := Finset.mem_Icc.mp (hA.1 hb)
  omega

/-- Pointwise ownership is a genuine consequence of the repository's Sidon
predicate, not an extra assumption imposed on the target. -/
theorem difference_pair_unique {N : ℕ} {A : Finset ℕ}
    (hA : Admissible N A) {a b c d : ℕ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hab : a < b) (hcd : c < d) (heq : b-a = d-c) :
    a = c ∧ b = d := by
  have hs : b+c = d+a := by omega
  rcases hA.2 b hb d hd c hc a ha hs with h | h
  · exact ⟨h.2.symm,h.1⟩
  · omega

theorem moment_nonneg (N : ℕ) (A : Finset ℕ) : 0 ≤ moment N A := by
  unfold moment
  positivity

/-- Explicit gap selection. No limit or compactness black box is needed
once the uniform profile and analytic adapters are supplied. -/
theorem scalar_gap (δ : ℝ) (hd : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ η < δ ∧ 0 ≤ ceiling - 2*η ∧
      256 * (1/12 - δ + η) < 27 * (ceiling - 2*η)^4 := by
  let η : ℝ := min (δ/4) (ceiling/8)
  have hη : 0 < η := lt_min (by linarith) (by linarith [ceiling_pos])
  have hηδ : η ≤ δ/4 := min_le_left _ _
  have hηc : η ≤ ceiling/8 := min_le_right _ _
  have hc : 0 ≤ ceiling - 2*η := by linarith
  have hcl : ceiling ≤ 1 := by
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have hpos := Real.sqrt_nonneg 2
    unfold ceiling
    nlinarith [sq_nonneg (Real.sqrt 2 - 3/2)]
  have hsum : 0 ≤ ceiling + (ceiling - 2*η) := by linarith [ceiling_pos]
  have hsum' : ceiling + (ceiling - 2*η) ≤ 2 := by linarith
  have hsq1 : ceiling^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hcl) (show 0 ≤ 1 + ceiling by linarith [ceiling_pos])]
  have hc1 : ceiling - 2*η ≤ 1 := by linarith
  have hsq2 : (ceiling - 2*η)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (show 0 ≤ 1 + (ceiling - 2*η) by linarith)]
  have hsqsum : 0 ≤ ceiling^2 + (ceiling - 2*η)^2 := by positivity
  have hsqsum' : ceiling^2 + (ceiling - 2*η)^2 ≤ 2 := by linarith
  have hprod := mul_le_mul hsum' hsqsum' hsqsum (by norm_num : (0 : ℝ) ≤ 2)
  have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2*η by linarith)
  have hid : ceiling^4 - (ceiling - 2*η)^4 =
      (2*η) * ((ceiling + (ceiling - 2*η)) *
        (ceiling^2 + (ceiling - 2*η)^2)) := by ring
  have hloss : ceiling^4 - (ceiling - 2*η)^4 ≤ 8*η := by
    rw [hid]
    linarith
  refine ⟨η,hη,by linarith,hc,?_⟩
  linarith [ceiling_fourth]

/-- The logical bridge: both open mathematical premises and the analytic
adapter are needed. The conclusion has a single epsilon and N₀ for ALL sets. -/
theorem uniform_of_profiles {Profile : Type*} (valid : Profile → Prop)
    (profileMoment : Profile → ℝ) (ha : AnalyticAdapter)
    (hg : ProfileGap valid profileMoment)
    (hi : InverseComplete valid profileMoment) : Target := by
  obtain ⟨δ,hd,hgap⟩ := hg
  obtain ⟨η,hη,_,hc,hstrict⟩ := scalar_gap δ hd
  obtain ⟨N₁,h₁⟩ := ha η hη
  obtain ⟨N₂,h₂⟩ := hi η hη
  refine ⟨η,hη,max 1 (max N₁ N₂),?_⟩
  intro N hN A hA
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hscale : 0 < scale N := by
    unfold scale
    positivity
  have hs : score N A ≤ ceiling - η := by
    by_contra! h
    obtain ⟨p,hp,hm⟩ := h₂ N hN₂ A hA h
    have hb := h₁ N hN₁ A hA
    have hmom : moment N A ≤ 1/12 - δ + η := by linarith [hgap p hp]
    have hle : ceiling - 2*η ≤ max 0 (score N A - η) := by
      exact le_trans (by linarith) (le_max_right _ _)
    have hp4 := pow_le_pow_left₀ hc hle 4
    linarith
  unfold score at hs
  have hh := (div_le_iff₀ hscale).mp hs
  linarith

#print axioms ceiling_pos
#print axioms ceiling_fourth
#print axioms missing_of_ge
#print axioms difference_pair_unique
#print axioms moment_nonneg
#print axioms scalar_gap
#print axioms uniform_of_profiles

end Erdos30.CeilingGap
