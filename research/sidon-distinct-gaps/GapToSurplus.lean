import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Exact missing implication for unbounded Sidon surplus

A modular Singer set of p+1 marks in a cyclic group of length
m = p²+p+1, rotated to its largest empty gap G, would fit in
N = m - G + 1 = p²+p+2-G consecutive integer positions.

This module isolates the elementary inequality converting a large gap
into a large surplus over √N. It makes *no existence claim* about
unbounded Singer gaps. That is the genuine missing mathematical input.
-/

namespace CyclicGapBudget

/-- If N = p²+p+2-G with G≥1, the exact gain p+1-√N
is bounded below by (G+p-1)/(2(p+1)). -/
theorem singer_gap_surplus_real {p N G : ℝ}
    (hp : 0 ≤ p) (hN : 0 ≤ N) (hG : 1 ≤ G)
    (hN_eq : N = p ^ 2 + p + 2 - G) :
    (G + p - 1) / (2 * (p + 1)) ≤ p + 1 - Real.sqrt N := by
  have hsnonneg : 0 ≤ Real.sqrt N := Real.sqrt_nonneg N
  have hssq : (Real.sqrt N) ^ 2 = N := Real.sq_sqrt hN
  have hNle : N ≤ (p + 1) ^ 2 := by
    rw [hN_eq]
    nlinarith
  have hsle : Real.sqrt N ≤ p + 1 := by
    nlinarith [sq_nonneg (Real.sqrt N + (p + 1))]
  have hmargin : 0 ≤ p + 1 - Real.sqrt N := by linarith
  have hidentity :
      (p + 1 - Real.sqrt N) * (p + 1 + Real.sqrt N) = G + p - 1 := by
    nlinarith [hssq, hN_eq]
  have hdenom : 0 < 2 * (p + 1) := by positivity
  apply (div_le_iff₀ hdenom).2
  have hsmall : 0 ≤ 2 * (p + 1) - (p + 1 + Real.sqrt N) := by
    linarith
  nlinarith [mul_nonneg hmargin hsmall]

/-- A Singer gap that pays for 2*C*(p+1) forces Sidon surplus ≥ C
after rotation; the geometric and construction steps remain separate. -/
theorem singer_gap_forces_excess {p N G C : ℝ}
    (hp : 0 ≤ p) (hN : 0 ≤ N) (hG : 1 ≤ G)
    (hN_eq : N = p ^ 2 + p + 2 - G)
    (hbig : 2 * C * (p + 1) ≤ G + p - 1) :
    C ≤ p + 1 - Real.sqrt N := by
  have hdenom : 0 < 2 * (p + 1) := by positivity
  have hratio : C ≤ (G + p - 1) / (2 * (p + 1)) := by
    apply (le_div_iff₀ hdenom).2
    nlinarith [hbig]
  exact hratio.trans (singer_gap_surplus_real hp hN hG hN_eq)

#print axioms CyclicGapBudget.singer_gap_surplus_real
#print axioms CyclicGapBudget.singer_gap_forces_excess

end CyclicGapBudget
