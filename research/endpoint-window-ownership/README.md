# Endpoint-window ownership: exact finite bridge

Claim/scope: isolated follow-up to `research/fang-owner-mask-stress-20261210`
at fc487316e3c21cca8128ff977e879c1b2ee5d3c8. No changes to Challenge,
Solution, the upstream formal-conjectures statement, or the registered bound.

Sources: the source Sidon condition in Challenge.lean; the three-defect
ledger and MIDDLE-MULTISCALE.md in Svyable/unsolved-math-lab, pinned at
4fa8a61353046a0e2193ea12edf53eaea8baeaf9; Fang stress tests on the parent
branch. Fang's paper is not imported as a theorem.

## Exact specification and dependency gap

Full research milestone: some absolute eta > 0 and N0 such that every
Sidon A in [1,N], N >= N0, satisfies |A| <= sqrt(N) +
(2sqrt(2)/3 - eta) N^(1/4). This is an intermediate upper bound, not the
full two-sided Erdős #30 conjecture.

The strongest missing lemma is uniform normalized three-defect coercivity
(on actual Sidon configurations approaching the method ceiling); the
quantitative lower bound must exceed any coefficient slack of the
chosen certificate. The inverse completeness and multiscale endpoint
obstruction are unproved. In particular, a strict hole is not necessarily
a globally missing difference, so charging a strict hole directly to
the global D term would be unsound.

Let owner label each point as left, middle, or right (or any partition).
For H >= 0, positive pairs with difference <= H are partitioned into
same-owner and cross-owner pairs. The exact identity is

    strict holes = global holes + number of short cross-owner pairs.

The identity holds for every owner assignment, including empty classes,
because the source Sidon condition gives injectivity of positive
differences. Each rectangle L x M of ordered short cross-owner pairs
therefore charges |L||M| to the strict hole budget (written consequence;
the Finset rectangle lemma is not yet Lean-checked). This corrects the
heuristic claim that a small cross count requires an entirely empty moat:
it instead bounds the number of nearby middle points.

For a window of H_N with |L_N| >= c N^(1/4) and strict holes
o(sqrt(N)), every middle subwindow whose points make short cross pairs
with all of L_N contains o(N^(1/4)) points. This is a written asymptotic
consequence only, not an independently Lean-checked limit theorem.
The next missing statement is to force a positive multiple of
N^(1/4) middle points into such a window, or charge the absence of
those points to V/B or globally missing differences, uniformly over
admissible scales. The endpoint count alone does not prove that.

## Replay

Toolchain: Lean v4.35.0-rc2; the checked core proof needs no Mathlib imports.
Repository Mathlib pin: 065356127b1dc0016f66b7283ce0ce2c4055aa55.
With the pinned Lean toolchain, use:
```sh
lean -DwarningAsError=true research/endpoint-window-ownership/EndpointWindow.lean
```
The core source passed twice in separate Lean processes with warnings
as errors; six declarations audited, no sorryAx or custom axioms.
See check.log for the replay and source hash. The initial core failure
(addition associativity) was repaired and is preserved in attempts/.
The Mathlib Finset draft was stopped during import/resource contention;
it is archived as an unverified .lean.txt candidate, not a checked result.
The rectangular product bound and limit implication remain outside the
certified scope. The Python replay independently checks 140 Sidon sets
and 38,646 windows/partitions, including a strict-vs-global counterexample.
No certification of the uniform coefficient or full #30.
