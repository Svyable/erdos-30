/-
  Erdős 30 — cho_s2 Challenge (Palomar per-variant package).
  Definitions vendored from FormalConjecturesForMathlib (Apache-2.0),
  identical to the root Challenge.lean. Statement is sorry here;
  the proof lives in the repository root modules.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic

open Filter

variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set such that all pairwise sums of elements are distinct
apart from coincidences forced by the commutativity of addition.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Finset

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- The maximum size of a Sidon set in the supplied `Finset`.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

end Finset

namespace Erdos30

/-- Let $h(N)$ be the maximum size of a Sidon set in $\{1, \dots, N\}$. -/
noncomputable abbrev h (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/-- Carter–Hunter–O'Bryant §2 hand-verifiable bound (Svyable-only variant):
$h(N) \le \sqrt N + 0.99529 N^{1/4} + O(1)$. This is NOT the Formal
Conjectures variant `carter_hunter_obryant` (coefficient 0.98183). -/
theorem cho_s2 : ∃ C : ℝ, ∀ᶠ N in atTop,
    (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99529 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  sorry

end Erdos30
