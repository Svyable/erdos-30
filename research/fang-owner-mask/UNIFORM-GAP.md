# Uniform missing-moment gap (research checkpoint)

Base: `fc487316e3c21cca8128ff977e879c1b2ee5d3c8`, PR #8. Toolchain: Lean v4.35.0-rc2; Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.

Target: an absolute epsilon > 0 such that all sufficiently large N and all Sidon A in [1,N] satisfy k <= sqrt(N) + (2 sqrt(2)/3 - epsilon) N^(1/4). This is an upper-bound refinement, not the full two-sided Erdos #30 conjecture.

## Spec and gap

Write c = 2 sqrt(2)/3, x = (k-sqrt(N))/N^(1/4). For each positive integer q, list the missing positive indices h_i with q*h_i not in A-A in increasing order. Define M_q = q^3/N^2 times the sum of h_i^2 for i <= floor(k/2). Let r_q = q/N^(3/4).

Fang, Hexagon 2612.01079v1, Theorem 2.4 (pp. 5–7), states a bound which algebraically implies 27 max(0,x-r_q)^4 <= 256 M_q. The source disclaims human verification. The Sidon-specific bound and its formal translation remain premises here, not checked Lean theorems.

Sufficient frontier lemma: there exist 0 < delta < c, integer Q >= 1 and N0 such that for every N >= N0 and every Sidon A in [1,N] of size k >= 2 with x >= c-delta, there exists an integer 1 <= q <= Q with M_q <= 1/12-delta. A single fixed q is sufficient but not necessary. Bounded choice of q is legitimate since for N sufficiently large Q/N^(3/4) <= delta. This is deliberately restricted to excess-positive near-ceiling sets: do not demand a gap of arbitrary Singer cuts. The deficit D = max(0,k/2 - number of missing indices <= H) in Fang Theorem 2.5 is not M_q, nor automatically the endpoint-profile defect. Any bridge must identify the precise definitions and prove the implication.

## Scalar implication

Let y = max(0,x-r_q). The identity 27 c^4 = 256/12 and the two inequalities yield y <= c and c^4-y^4 >= 256 delta/27. Since 0 <= y <= c <= 1, factor the fourth-power difference to obtain c^4-y^4 <= 4(c-y). Hence y <= c-64 delta/27. If r_q <= delta then x <= c-37 delta/27 <= c-delta. The near-ceiling-only condition suffices, because outside the regime the desired bound already holds.

`FangGap.lean` isolates the scalar proof candidate, including rounding. It introduces no axioms or admissions. It does not prove the Sidon-specific moment inequality, the uniform frontier lemma, or a full conjecture. Do not call it certified until a successful pinned Lean run with standard-only transitive axioms.

## Stress test and replay

`python3 research/fang-owner-mask/replay.py` exited 0 on this checkout: PASS: 100 exact samples, 66 non-Sidon, 36 endpoint-mask survivors; AP-free N=57 witness. Weak endpoint-pair uniqueness and disjoint endpoint/middle supports do not ensure middle uniqueness. These are finite regression witnesses, not an asymptotic contradiction or a test of the stronger Theorem 2.3 law.

Lean replay: from a checkout with the pinned mathlib cache, `lake env lean -DwarningAsError=true research/fang-owner-mask/FangGap.lean`. The file prints its theorem axioms. Separately replay `lake env lean -DwarningAsError=true research/fang-owner-mask/FangOwnerMask.lean`. No new upper bound unless both combinatorial premises and the scalar bridge are certified and composed.

Observed Lean status (2026-12-10): local proof replay interrupted under machine contention before a result or axiom audit was emitted. Prior broad-import and finite witness invocations also interrupted; no Lean certification claimed.
