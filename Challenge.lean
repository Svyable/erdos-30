/-
  Erdős 30 — Challenge (Palomar-style package; NOT a repo, no submission yet).

  Problem (erdosproblems.com/30): let `h(N)` be the maximum size of a Sidon
  set in `{1, …, N}`. Erdős–Turán [ErTu41] proved `h(N) ≤ N^{1/2} + O(N^{1/4})`.

  Statements below are copied from
  `FormalConjectures/ErdosProblems/30.lean` (fc clone, local HEAD 356751ee;
  re-verified against upstream `main` 2026-12-08: `erdos_turan` still a
  `sorry` with no `formal_proof` link; `lindstrom` still carries the Palomar
  link `PALOMAR-2026-11-29-000061`; `singer` still a `sorry`).

  The `IsSidon` / `maxSidonSubsetCard` API is vendored from
  `FormalConjecturesForMathlib/Combinatorics/Basic.lean` (Apache-2.0,
  google-deepmind/formal-conjectures) so that the statements here are
  identical to the fc ones. `Solution.lean` proves `erdos_turan`; it does
  NOT import this file (Palomar convention: the comparator checks the two
  files agree textually).

  Status: `erdos_turan` and `lindstrom` are `sorry`-marked TODOs HERE.
  The proof lives in `Erdos30.lean` / `Solution.lean`.
-/
module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

open Filter

variable {α : Type*} [AddCommMonoid α]

/-- A Sidon set is a set such that all pairwise sums of elements are distinct
apart from coincidences forced by the commutativity of addition.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
def IsSidon (A : Set α) : Prop := ∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
  i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Set

/-- A subset of a Sidon set is Sidon.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
theorem IsSidon.subset {A B : Set α} (hB : IsSidon B) (hAB : A ⊆ B) : IsSidon A :=
  fun _ _ _ _ _ _ _ _ _ ↦ hB _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) _ (hAB ‹_›) ‹_›

end Set

namespace Finset

instance (A : Finset α) [DecidableEq α] : Decidable (IsSidon (A : Set α)) := by
  refine decidable_of_iff (∀ᵉ (i₁ ∈ A) (j₁ ∈ A) (i₂ ∈ A) (j₂ ∈ A),
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) ?_
  rfl

/-- The maximum size of a Sidon set in the supplied `Finset`.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
def maxSidonSubsetCard (A : Finset α) [DecidableEq α] : ℕ :=
  (A.powerset.filter fun B : Finset α ↦ IsSidon (B : Set α)).sup Finset.card

/-- A finite set has a Sidon subset of size at least $n > 0$ iff it has one of
size exactly $n$.
Vendored from `FormalConjecturesForMathlib/Combinatorics/Basic.lean`. -/
theorem le_maxSidonSubsetCard_iff [DecidableEq α] (n : ℕ) (hn : 0 < n) (A : Finset α) :
    n ≤ A.maxSidonSubsetCard ↔
      ∃ B ⊆ A, B.card = n ∧ IsSidon (B : Set α) := by
  rw [Finset.maxSidonSubsetCard, Finset.le_sup_iff hn]
  constructor
  · rintro ⟨B, hB, hnB⟩
    obtain ⟨C, hCB, hC⟩ := Finset.exists_subset_card_eq hnB
    obtain ⟨hBA, hB⟩ := Finset.mem_filter.mp hB
    exact ⟨C, hCB.trans (Finset.mem_powerset.mp hBA), hC,
      Set.IsSidon.subset hB (Finset.coe_subset.mpr hCB)⟩
  · rintro ⟨B, hBA, rfl, hB⟩
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBA, hB⟩, le_rfl⟩

end Finset

namespace Erdos30

/--
Let $h(N)$ be the maximum size of a Sidon set in $\{1, \dots, N\}$.
-/
noncomputable abbrev h (N : ℕ) : ℕ := Finset.maxSidonSubsetCard (Finset.Icc 1 N)

/--
Erdős and Turán [ErTu41] proved $h(N) \le \sqrt N + O(N^{1/4})$.

This is an upper bound only. A statement with `=O` would also assert the lower bound
$h(N) \ge \sqrt N - O(N^{1/4})$, which is not part of this result.
-/
theorem erdos_turan :
    ∃ C : ℝ, ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + C * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  sorry

/--
The proofs of Erdős–Turán [ErTu41] and Lindström [Li69] in fact give, for all $N$,
$h(N) \le N^{1/2} + N^{1/4} + 1$.

Already registered as `PALOMAR-2026-11-29-000061` (linked from fc) — DO NOT
re-register this statement. It is stated here only as the intermediate
lemma from which `erdos_turan` follows (take `C = 2`, using `1 ≤ N^{1/4}`
for `N ≥ 1`).
-/
theorem lindstrom (N : ℕ) :
    (h N : ℝ) ≤ (N : ℝ).sqrt + (N : ℝ) ^ (4⁻¹ : ℝ) + 1 := by
  sorry

end Erdos30
