/-
Erdos #44 empty_start variant: classical formalization, not new mathematics.

Exact target: google-deepmind/formal-conjectures
FormalConjectures/ErdosProblems/44.lean (blob 0d70210e1d78b782b33a4c64514f148e9981e89f).
The theorem statement below is the upstream statement, using the identical
vendored IsSidon definition in Erdos30.lean.

Pyramid: Singer.lean (merged #18, 022692c97cd8ada24607e87263f9c1340eca49b7).
Bridge: the finite maximum is attained, including its zero boundary.
Clone: transfer only the certified numerical bound, prove the witness
interface here, then recheck the exact target in CI.

Literature: Singer (1938), Trans. Amer. Math. Soc. 43, 377-385;
https://www.erdosproblems.com/44 ; the imported proof uses Bose-Chowla
and prime gaps o(x), as documented in Singer.lean.
No new Sidon asymptotic, nonempty-start extension, or novelty claim.
-/
import Singer
import Mathlib.Tactic

open Filter

namespace Erdos44

/-- The maximum-cardinality definition has a witness even at N=0. -/
theorem max_attained (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
      IsSidon (A : Set ℕ) ∧ A.card = Erdos30.h N := by
  by_cases hz : Erdos30.h N = 0
  · refine ⟨∅, by simp, ?_, by simp [hz]⟩
    simp [IsSidon]
  · have hp : 0 < Erdos30.h N := Nat.pos_of_ne_zero hz
    obtain ⟨A,hsub,hcard,hsid⟩ :=
      (Finset.le_maxSidonSubsetCard_iff (Erdos30.h N) hp (Finset.Icc 1 N)).mp
        (le_refl (Erdos30.h N))
    exact ⟨A,hsub,hsid,hcard⟩

/-- Numerical and witness forms are equivalent for ALL real thresholds. -/
theorem witness_iff (N : ℕ) (t : ℝ) :
    t ≤ (Erdos30.h N : ℝ) ↔
      ∃ᵉ (A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ t ≤ A.card := by
  constructor
  · intro ht
    obtain ⟨A,hsub,hsid,hcard⟩ := max_attained N
    exact ⟨A,hsub,hsid,by simpa only [hcard] using ht⟩
  · rintro ⟨A,hsub,hsid,ht⟩
    have hle : A.card ≤ Erdos30.h N := by
      by_cases hz : A.card = 0
      · rw [hz]
        exact Nat.zero_le _
      · exact (Finset.le_maxSidonSubsetCard_iff A.card (Nat.pos_of_ne_zero hz)
          (Finset.Icc 1 N)).mpr ⟨A,hsub,rfl,hsid⟩
    exact ht.trans (by exact_mod_cast hle)

/-- Exact FC empty-start variant. All analytic dependencies are proved
in the imported module; no new hypotheses. -/
theorem erdos_44.variants.empty_start : ∀ᵉ (ε > (0 : ℝ)), ∀ᶠ (M : ℕ) in Filter.atTop,
    ∃ᵉ (A ⊆ Finset.Icc 1 M), IsSidon (A : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ A.card := by
  intro ε hε
  filter_upwards [Erdos30.erdos_30.variants.singer ε hε] with M hM
  exact (witness_iff M _).mp hM

/-- Reverse bridge: the two entire asymptotic statements are equivalent,
not just an implication valid along a subsequence. -/
theorem empty_start_iff_singer :
    (∀ᵉ (ε > (0 : ℝ)), ∀ᶠ (M : ℕ) in Filter.atTop,
      ∃ᵉ (A ⊆ Finset.Icc 1 M), IsSidon (A : Set ℕ) ∧ (1 - ε) * Real.sqrt M ≤ A.card) ↔
    (∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ Erdos30.h N) := by
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with M hM
    exact (witness_iff M _).mpr hM
  · intro h ε hε
    filter_upwards [h ε hε] with M hM
    exact (witness_iff M _).mp hM

/-! Tests: positive, falsifier, zero boundary, and threshold perturbation.
The false case rules out silently rounding a real threshold down. -/

theorem positive_test :
    ∃ᵉ (A ⊆ Finset.Icc 1 4), IsSidon (A : Set ℕ) ∧ (3 : ℝ) ≤ A.card := by
  refine ⟨{1,2,4},by decide,by decide,?_⟩
  norm_num

theorem zero_boundary : Erdos30.h 0 = 0 := by
  decide

theorem threshold_perturbation :
    (∃ᵉ (A ⊆ Finset.Icc 1 1), IsSidon (A : Set ℕ) ∧ (1 : ℝ) ≤ A.card) ∧
    ¬ (∃ᵉ (A ⊆ Finset.Icc 1 1), IsSidon (A : Set ℕ) ∧ (3/2 : ℝ) ≤ A.card) := by
  constructor
  · exact ⟨{1},by decide,by decide,by norm_num⟩
  · rintro ⟨A,hsub,_,hcard⟩
    have hc : A.card ≤ 1 := by
      simpa using Finset.card_le_card hsub
    have hc' : (A.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith

end Erdos44

#print axioms Erdos44.max_attained
#print axioms Erdos44.witness_iff
#print axioms Erdos44.erdos_44.variants.empty_start
#print axioms Erdos44.empty_start_iff_singer
#print axioms Erdos44.positive_test
#print axioms Erdos44.zero_boundary
#print axioms Erdos44.threshold_perturbation
