/- Front 2 combined certificate: scalar interface lemma ONLY.
   Core Lean, no Mathlib. This checks the final epsilon arithmetic
   in COMBINED-CERTIFICATE.md §2; it proves nothing about Sidon sets,
   certificates, or hypotheses (H1)-(H3). Quantities are scaled
   integers standing for the real coefficient-scale terms. -/

/-- If gain + payment exceeds tau + loss, the net margin is positive. -/
theorem margin_pos (gain tau loss payment : Int)
    (h : tau + loss < gain + payment) :
    0 < gain - tau - loss + payment := by omega

/-- Profile-tight coefficient bound: c ≤ floor - margin, margin > 0,
    hence c < floor. (floor, c scaled integers.) -/
theorem coeff_lt_floor (floor c gain tau loss payment : Int)
    (hbound : c ≤ floor + tau - gain + loss - payment)
    (h : tau + loss < gain + payment) :
    c < floor := by omega

/-- Epsilon as half the min of the two margins is positive when both
    margins are (stated doubled to stay in integers). -/
theorem epsilon_pos (kappa1 gain tau loss payment : Int)
    (hk : 0 < kappa1)
    (h : tau + loss < gain + payment) :
    0 < min kappa1 (gain - tau - loss + payment) := by
  omega

#print axioms margin_pos
#print axioms coeff_lt_floor
#print axioms epsilon_pos
