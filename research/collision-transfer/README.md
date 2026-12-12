# Reversible collision transfer

Independent of Fang's analytic results and the Hou–Zhao profile inverse. For a finite integer set A in [lo,hi], let r(d) count positive-difference representations and C(d)=binom(r(d),2). A collision is canonically encoded (a,b,c,e), with a<c, a<b, c<e, b-a=e-c. Necessarily b<e.

The involution (a,b,c,e) -> (a,c,b,e) preserves validity and every participating mark. Its two gap lengths sum exactly to e-a. It exchanges strictly separated with crossing collisions, while b=c (a three-term progression) is fixed. Thus if R counts distinct four-mark configurations a<b<c<e with a+e=b+c, and P counts three-term arithmetic progressions, then sum C(d)=2R+P. These are exact finite counting consequences of the involution, not claimed as kernel-checked counting identities.

Writing L=hi-lo, for every integer H>=0, the involution injects collisions with d>=L-H into collisions with d<=H, even after restricting to any flip-invariant property of the participating marks (in particular touching the endpoint region). In particular sum_{d>L/2} C(d) <= sum_{d<=L/2} C(d). The half-diameter uniqueness test is therefore equivalent to full positive-difference uniqueness. This gives a finite reduction, not a new upper bound for Sidon sets.

Exact replay: all 8190 subsets of intervals of lengths 1 through 12 passed the involution, span, tail-to-head and count assertions; 264 nonzero cases attain the factor-two inequality. The 100 outcomes from the m=2 balanced block law in PR #8 have aggregate collision count 108, short count 88, four-point count 30, and AP count 48. The AP-free N=57 endpoint-mask survivor has exactly two collisions, one four-point configuration, and no AP.

## Frontier

This adds a pointwise second-factorial-moment test to first-moment averaged differences. It does not imply that a law with positive expected collision count lacks a Sidon realization, nor that a true Sidon set has a positive normalized profile D. The half-diameter cutoff is macroscopic; only the near-diameter tail maps into a microscopic cutoff H. To make progress toward the fixed epsilon theorem, prove a positive limiting lower bound on a suitable endpoint-conditioned collision or cover defect on every profile approaching the method ceiling, and separately establish inverse completeness. Neither is proved here. No priority claim.

## Replay

python3 research/collision-transfer/replay.py
lean -DwarningAsError=true research/collision-transfer/CollisionTransfer.lean

Python replay passed locally. Lean candidate has no placeholders or introduced axioms; kernel replay is pending. The CI workflow checks the standalone module and transitive axioms.

## Exact endpoint rectangle inverse (follow-up)

For an interval [lo,hi] of length L=hi-lo and 2H<L, a collision of gap d>=L-H has starts a<c and ends b<e. Its two short owners satisfy c<=lo+H, b>=hi-H, c-a=e-b>0 and (c-lo)+(hi-e)<=H. Conversely these conditions reconstruct the original repeated long difference b-a=e-c>=L-H. This is an exact bijection after the middle transposition, not just a necessary mask. The deficit budget is essential for the converse; disjoint endpoint gap supports are sufficient but not necessary to prevent every collision in a specified tail. Independent JS exhaustive check: 43,692 subset/cutoff pairs, 25,423 matched rectangle witnesses, no mismatch. The committed Python replay now checks equality of the full witness sets. New Lean declarations: tail_collision_iff_endpoint_rectangle and tail_collision_requires_shared_endpoint_gap. Prior CI reported standard axioms on 8 audited declarations; half_window_iff failed because omega saw opaque record projections in the reversed branch. The repair proves the two scalar inequalities before constructing the record. All 11 declarations require fresh CI replay. No uniform profile D-gap or inverse completeness claimed.
