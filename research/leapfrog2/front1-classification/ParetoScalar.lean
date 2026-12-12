/-
Scalar Pareto bookkeeping for the Sidon classification frontier
(CLASSIFICATION.md). Real-number algebra only; analysis inputs
(three-defect identity, V-LSC, V-tightness, inverse theorems) are
written-only and NOT formalised here.
  eta = d + (v - budget) + e,  budget + floor = 1,  eta = floor - c.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace ParetoFrontier

/-- Pareto identity: coefficient deficit splits into D-mass plus V-excess. -/
theorem pareto_identity
    (c d v e budget floor : ℝ)
    (hbf : budget + floor = 1)
    (hc : c = 1 - d - v + e) :
    floor - c = d + (v - budget) - e := by
  linarith

/-- Corner exclusion: D-gap δ + V-LSC (v ≥ budget - ε) ⟹ c ≤ floor - δ + 2ε. -/
theorem corner_exclusion
    (c d v e δ ε budget floor : ℝ)
    (hbf : budget + floor = 1)
    (hc : c = 1 - d - v + e)
    (hd : δ ≤ d) (hv : budget - ε ≤ v) (he : e ≤ ε) :
    c ≤ floor - δ + 2 * ε := by
  linarith

/-- Near-extremal stability: deficit ≤ η and v ≥ budget - ε force
d ≤ η + ε + e' and v - budget ≤ η + e' (e' = |error| bound). -/
theorem stability_of_near_extremal
    (c d v e η ε budget floor : ℝ)
    (hbf : budget + floor = 1)
    (hc : c = 1 - d - v + e)
    (hη : floor - η ≤ c) (hv : budget - ε ≤ v)
    (hd : 0 ≤ d) (he : e ≤ ε) :
    d ≤ η + 2 * ε ∧ v - budget ≤ η + ε := by
  constructor <;> linarith

/-- Cyclic corner: d ≥ 1/2 in profile class ⟹ c ≤ floor - 1/2 + 2ε. -/
theorem cyclic_corner
    (c d v e ε budget floor : ℝ)
    (hbf : budget + floor = 1)
    (hc : c = 1 - d - v + e)
    (hd : 1 / 2 ≤ d) (hv : budget - ε ≤ v) (he : e ≤ ε) :
    c ≤ floor - 1 / 2 + 2 * ε := by
  linarith

end ParetoFrontier

#print axioms ParetoFrontier.pareto_identity
#print axioms ParetoFrontier.corner_exclusion
#print axioms ParetoFrontier.stability_of_near_extremal
#print axioms ParetoFrontier.cyclic_corner
