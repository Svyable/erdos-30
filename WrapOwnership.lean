/-
  Erdős #30 Front 1 — finite wrap-ownership brick (internal research).

  For a Sidon set `A` (difference form) and disjoint end clusters
  `L R ⊆ A`, the wrap values `l + N - r` (`l ∈ L`, `r ∈ R`) are all
  distinct: `|W| = |L| * |R|`.  Hence the exact dichotomy

    |L| * |R| = |W ∩ Δ| + |W \ Δ|

  for any difference set `Δ`: either many wrap values are missing
  (paying into the weighted missing-difference moment `D`), or many
  are present (owned by short pairs — the joint-ownership horn a
  falsifier of the D-gap must realise).  Cyclic Sidon sets realise
  the first horn entirely (`W ∩ Δ = ∅`); that is the written cyclic
  lemma, here reduced to its finite counting core.

  This module proves ONLY the finite counting core.  It does not
  prove a D-gap, ML/OWN, or any coefficient bound.  The asymptotic
  implication (wrap dichotomy at atom scale + profile class +
  inverse completeness ⟹ uniform ε, conditional on the present horn
  being excluded) is written-only in REPORT.md.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace WrapOwnership

/-- Sidon in difference form: equal differences come from equal or
swapped pairs. -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Wrap values of two end clusters at modulus/scale `N`. -/
def wrapSet (L R : Finset ℤ) (N : ℤ) : Finset ℤ :=
  (L ×ˢ R).image fun p => p.1 + N - p.2

/-- Cross-injectivity: for disjoint clusters in a Sidon set, the map
`(l, r) ↦ l + N - r` is injective on `L ×ˢ R`.  The swapped
alternative would force `l ∈ R`, contradicting disjointness. -/
theorem wrap_injOn {A L R : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 + N - p.2) ↑(L ×ˢ R) := by
  intro p hp q hq h
  simp only [Finset.mem_coe, Finset.mem_product] at hp hq
  have h' : p.1 + N - p.2 = q.1 + N - q.2 := h
  have hdiff : p.1 - p.2 = q.1 - q.2 := by omega
  rcases hA p.1 (hL hp.1) p.2 (hR hp.2) q.1 (hL hq.1) q.2 (hR hq.2) hdiff with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · -- p.1 = q.2 ∈ R and p.1 ∈ L contradicts disjointness
    exfalso
    have : p.1 ∈ L ∩ R := Finset.mem_inter.mpr ⟨hp.1, h1 ▸ hq.2⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at this
    exact Finset.notMem_empty p.1 this

/-- Cardinality of the wrap set: `|W| = |L| * |R|`. -/
theorem card_wrapSet {A L R : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    (wrapSet L R N).card = L.card * R.card := by
  unfold wrapSet
  rw [Finset.card_image_of_injOn (wrap_injOn hA hL hR hdisj),
    Finset.card_product]

/-- Exact present/missing dichotomy for wrap values against any
difference set `Δ`. -/
theorem wrap_dichotomy {A L R Δ : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    L.card * R.card =
      ((wrapSet L R N) ∩ Δ).card + ((wrapSet L R N) \ Δ).card := by
  rw [← card_wrapSet hA hL hR hdisj]
  exact (Finset.card_inter_add_card_sdiff _ _).symm

/-- Weighted missing-moment payment: if every missing wrap value
carries weight at least `γ ≥ 0`, the missing moment over the wrap
set is at least `γ * |W \ Δ|`.  With boxcar weights
`w d = (1 - d/H)/H` and wrap values `≤ 2s+1 < H`, one may take
`γ = (1 - (2s+1)/H)/H`; the asymptotic bookkeeping is in REPORT.md. -/
theorem missing_weight_ge {W Δ : Finset ℤ} {w : ℤ → ℝ} {γ : ℝ}
    (hγ : ∀ d ∈ W \ Δ, γ ≤ w d) :
    γ * ((W \ Δ).card : ℝ) ≤ ∑ d ∈ W \ Δ, w d := by
  have hconst : γ * ((W \ Δ).card : ℝ) = ∑ _d ∈ W \ Δ, γ := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hconst]
  exact Finset.sum_le_sum hγ

end WrapOwnership

#print axioms WrapOwnership.card_wrapSet
#print axioms WrapOwnership.wrap_dichotomy
#print axioms WrapOwnership.missing_weight_ge
