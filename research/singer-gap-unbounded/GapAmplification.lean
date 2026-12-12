import Erdos30
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Singer gap amplification: the exact analytic bridge

For Singer parameters M = p² + p + 1, cutting a cyclic gap of length g
leaves an interval of length N = M - g + 1.  This file **does not claim**
that large gaps exist.  Instead it proves, using the repository's actual
Erdos30.h, that any certified (p+1)-point Sidon set in the cut interval
forces a quantitative excess over sqrt N.

Source -> target:
* Source: g <= M+1 and p+1 <= h (M-g+1).
* Target: p+g-1 <= 2(p+1)(h(N)-sqrt N).
* Missing: existence of Singer cuts with g/p unbounded (and their
  exact-source formalization).  The source is a hypothesis, never an axiom.

The finite scale version eliminates asymptotic handwaving: a gap of length
at least 2(p+1)(K+1) guarantees excess >= K. This is a conditional
reduction, not an unconditional resolution of Erdős #30 and not a new
claim about the mathematics of Singer sets.
-/

namespace Erdos30

/-- Endpoint of an integer interval obtained by cutting a cyclic gap. -/
def singerCutEndpoint (p g : ℕ) : ℕ := p ^ 2 + p + 2 - g

/-- Pure arithmetic: the cut has exactly the asserted endpoint. -/
theorem singerCutEndpoint_cast (p g : ℕ) (hg : g ≤ p ^ 2 + p + 2) :
    (singerCutEndpoint p g : ℝ) =
      (p : ℝ) ^ 2 + (p : ℝ) + 2 - (g : ℝ) := by
  unfold singerCutEndpoint
  rw [Nat.cast_sub hg]
  push_cast
  ring

/-- Square-root factorization of the precise excess of the Singer size. -/
theorem singerCut_margin_factorization (p g : ℕ)
    (hg : g ≤ p ^ 2 + p + 2) :
    ((p : ℝ) + 1 - Real.sqrt (singerCutEndpoint p g : ℝ)) *
      ((p : ℝ) + 1 + Real.sqrt (singerCutEndpoint p g : ℝ)) =
      (p : ℝ) + (g : ℝ) - 1 := by
  have hs : (Real.sqrt (singerCutEndpoint p g : ℝ)) ^ 2 =
      (singerCutEndpoint p g : ℝ) :=
    Real.sq_sqrt (Nat.cast_nonneg _)
  rw [singerCutEndpoint_cast p g hg] at hs ⊢
  nlinarith

/-- Exact finite amplification. The Sidon construction is the *input*,
not silently supplied by this theorem. -/
theorem singerCut_excess_scale (p g : ℕ)
    (hg : g ≤ p ^ 2 + p + 2)
    (hcard : p + 1 ≤ h (singerCutEndpoint p g)) :
    (p : ℝ) + (g : ℝ) - 1 ≤
      2 * ((p : ℝ) + 1) *
        ((h (singerCutEndpoint p g) : ℝ) -
          Real.sqrt (singerCutEndpoint p g : ℝ)) := by
  have hcardR : (p : ℝ) + 1 ≤ (h (singerCutEndpoint p g) : ℝ) := by
    exact_mod_cast hcard
  have hmul : 2 * ((p : ℝ) + 1) *
        (((p : ℝ) + 1) - Real.sqrt (singerCutEndpoint p g : ℝ)) ≤
      2 * ((p : ℝ) + 1) *
        ((h (singerCutEndpoint p g) : ℝ) -
          Real.sqrt (singerCutEndpoint p g : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hfac := singerCut_margin_factorization p g hg
  nlinarith [sq_nonneg ((p : ℝ) + 1 -
    Real.sqrt (singerCutEndpoint p g : ℝ))]

/-- A cut gap of length 2(p+1)(K+1) suffices for an excess of at least K. -/
theorem singerCut_excess_at_least (p g K : ℕ)
    (hp : 1 ≤ p)
    (hg : g ≤ p ^ 2 + p + 2)
    (hcard : p + 1 ≤ h (singerCutEndpoint p g))
    (hgap : 2 * (p + 1) * (K + 1) ≤ g) :
    (K : ℝ) ≤
      (h (singerCutEndpoint p g) : ℝ) -
        Real.sqrt (singerCutEndpoint p g : ℝ) := by
  have hscale := singerCut_excess_scale p g hg hcard
  have hgapR : (2 * (p + 1) * (K + 1) : ℝ) ≤ (g : ℝ) := by
    exact_mod_cast hgap
  have hpR : 1 ≤ (p : ℝ) := by exact_mod_cast hp
  have hmul : 2 * ((p : ℝ) + 1) * (K : ℝ) ≤
      2 * ((p : ℝ) + 1) *
        ((h (singerCutEndpoint p g) : ℝ) -
          Real.sqrt (singerCutEndpoint p g : ℝ)) := by
    push_cast at hgapR
    nlinarith
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 2 * ((p : ℝ) + 1))).mp hmul

/-- The precise missing large-gap/cut input implies unbounded positive
Sidon excess along endpoints. This is a *conditional* theorem.
The prime restriction records the intended Singer source. -/
theorem singerCuts_unbounded_excess
    (H : ∀ K : ℕ, ∃ p g : ℕ,
      p.Prime ∧ g ≤ p ^ 2 + p + 2 ∧
      p + 1 ≤ h (singerCutEndpoint p g) ∧
      2 * (p + 1) * (K + 1) ≤ g) :
    ∀ K : ℕ, ∃ N : ℕ,
      (K : ℝ) ≤ (h N : ℝ) - Real.sqrt (N : ℝ) := by
  intro K
  obtain ⟨p, g, hp, hg, hcard, hgap⟩ := H K
  exact ⟨singerCutEndpoint p g,
    singerCut_excess_at_least p g K hp.pos hg hcard hgap⟩

#print axioms Erdos30.singerCutEndpoint_cast
#print axioms Erdos30.singerCut_margin_factorization
#print axioms Erdos30.singerCut_excess_scale
#print axioms Erdos30.singerCut_excess_at_least
#print axioms Erdos30.singerCuts_unbounded_excess

end Erdos30
