# Translation reservoirs: exact obstruction oracle and bounded-group barrier

2026-12-12. WRITTEN + COMPUTATIONAL; agent-assisted. Not Lean-certified; no novelty, uniform coefficient gap or solution claim.

## Target and provenance

Attack the scaling residual in PR #45, head 8938da70b60dc852a560b1a3b49e2246914bf7f6, research/joint2-owner-coupling/README.md, following merged PR #36 (joint location cap). The full target remains Erdős #30, https://www.erdosproblems.com/30, and the two-joint conditional spec in research/two-joint/README.md (blob 3946822d2c4e2bf7a372b4e578b5761c2f0b8d76). The concrete uniform profile forcing/demand inequality is still not proved. This is stacked on PR #45 rather than independently duplicating its files; no proof status inherited. General greedy avoidance and affine collision counting are elementary; literature/Palomar duplicate audit not completed for this supporting lemma, no novelty assertion.

## Exact translation oracle

Write Δ(F) for the distinct positive differences of a finite Sidon set F⊂Z. Fix a positive lag d∉Δ(F), a finite set R of positive reserved future lags disjoint from Δ(F)∪{d}, and a proposed new pair P_x={x,x+d}. Want P_x disjoint from F, F∪P_x Sidon, and Δ(F∪P_x)∩R=∅.

Attach affine labels f↦(0,f) for f∈F and two new labels (1,0),(1,d), representing ax+b. Form all ordered differences between distinct labels, each affine. The exact forbidden set B consists of:
1. roots x=f or x=f-d, for f∈F (overlap);
2. integer roots of equality between two distinct ordered label differences;
3. integer roots of equality of any variable ordered difference to ±r, r∈R.

There is no identically equal pair of distinct ordered differences. Indeed, coefficient zero differences are old-old and ±d: distinct by Sidon and d∉Δ(F). Equal coefficient +1 differences have form x+h-f with h∈{0,d}, f∈F. Equality of constants forces identical labels or a difference ±d between old marks, impossible. Coefficient -1 is the negative case. Constant differences cannot belong to ±R. Thus every root in items 2–3 comes from a nonconstant affine equation and is unique if integral. Outside B the marks are distinct, all nonzero oriented differences distinct, and all future lags untouched; conversely every failed condition lies in B. This gives a necessary AND sufficient arithmetic filter, not just a heuristic score. It never confuses different pairs sharing an endpoint with a repeated difference.

## Theorem 1: relative forbidden-translation count

Let E⊆F be a fixed Sidon base, m=|E|, t=|F\E|, L=|F|+2. Let X be any finite reservoir of integer translations x such that P_x is disjoint from E and E∪P_x is Sidon. Then

    |X∩B| ≤ 2t + 24t L² + 4|F||R|.                 (1)

Proof: an overlap inside X can only be with F\E, so at most 2t. A collision with disjoint marks cannot be wholly inside F (Sidon) or wholly inside E∪P_x (reservoir condition). It therefore involves at least one of two new labels and one of t extra old labels. An equality between two ordered differences has four slots. Choose a new-label slot (4 choices), its label (2), a distinct extra-old slot (3), its label (t), then the two remaining labels (at most L²): at most 24t L² potential equations, each having at most one root by the oracle. This overcounts and is harmless. A future-lag violation is from a new-old difference, since old-old and new-new differences avoid R. There are at most 4|F||R| roots from choosing the new label, old mark and sign of the reserved lag. Sum. No spacing assumption or randomness needed.

The proof deliberately restricts reservoirs to owners disjoint from E. Actual owners touching E may still contribute to the singleton cap; to use the result, the disjoint reservoir must attain (or nearly attain) that same cap. This is a hypothesis, not silently inferred.

## Theorem 2: simultaneous choice with large reservoirs

Let G be a set of g distinct positive unspent lags relative to E. For each d∈G, specify a finite reservoir X_d of individually E-compatible, E-disjoint pairs of lag d, all lying in the admissible position domain U. Put

    K(m,g) = 4(g−1) + 48(g−1)(m+2g)² + 4(m+2g)(g−1).

If |X_d|>K(m,g) for each d∈G, then there exists one pair from every reservoir with Sidon union with E.

Proof: pick lags in any order. Initially F=E, every lag in G unspent. At a step, d is the current lag and R is the remaining future lags. Maintain that Δ(F) avoids d and R. Previously chosen pairs contribute at most t≤2(g−1) extra points, L≤m+2g, |R|≤g−1. Formula (1) bounds forbidden translations by K. Strict cardinality ensures a legal choice. Add the pair and continue; item 3 preserves the invariant. The proof does not claim that a choice with small reservoir is impossible. The threshold is sufficient, not sharp.

## Budget consequence: pinpoint the next scarce object

Use the singleton caps v_d and anchored weights of PR #45. For a nonnegative tolerance τ_d, define the near-maximal reservoir as all x such that (x,x+d) is a candidate, disjoint from E, and w(x,x+d)≥v_d−τ_d. For a group G let v_G be the maximum total selected weight over compatible choices of at most one owner per lag, allowing omissions. If all reservoirs satisfy the theorem, then

    0 ≤ ∑_{d∈G} v_d − v_G ≤ ∑_{d∈G} τ_d.

In particular large exact-maximal reservoirs kill positive savings in that entire group, including all two-, three- and four-lag tests.

For any fixed r≥1, call d scarce if its reservoir size is at most K(m,r). Consider disjoint groups of size at most r; every group avoiding scarce lags loses at most its tolerance sum. More generally the same statement holds for a nonnegative weighted packing of groups, with total weight incident on each lag at most one. If V=max_d v_d, the total savings in any such packing is bounded above by

    ∑_d τ_d + r V · (# scarce lags).

Proof: good groups contribute at most the weighted sum of their tolerances, bounded by the total tolerances by incidence capacity. Bad groups each lose at most rV. Their total packing weight is at most the sum of incident packing weights on scarce lags, which is at most the number of scarce lags. This is an obstruction to the *proof method*, not an upper bound on the Sidon coefficient.

At the endpoint scale m=O(N^(1/4)), fixed r gives K=O_r(N^(1/2)). Therefore bounded-size owner coupling at positive total savings must price scarcity of near-maximal translations on this scale (or exploit groups whose size grows, or a different global argument). For the previous budget, identify the actual admissible strip and calculate reservoirs against the fixed endpoints; do not assume broad reservoirs from density or weak convergence. If all lag reservoirs are broad, zero-tolerance fixed-group packing is powerless. This is an exact conditional kill criterion and a way to focus certificates where savings are possible. No statement that the real near-extremal profile has broad or scarce reservoirs is made.

## Reproducible exact tests

Run python3 check.py and python3 -O check.py in this directory. Both were executed locally with exit 0 and identical output:

    forbidden-set cases 678 exact membership comparisons 18984 relative bounds 2214
    positive, collision, boundary, reservation controls pass

Enumeration: every Sidon F⊆{0,…,7} of cardinality at most four; every unused d≤6; R empty or all remaining unused lags≤6; x in [-12,15]. Test the affine root set against direct collision/overlap/reservation enumeration; check (1) for nested bases obtained by removing a suffix of sorted F. Finite evidence verifies implementation on these inputs, not the universal proof. Explicit require checks survive -O. Controls: F={0,1,4}, d=2, x=5 is disjoint but creates a collision, x=10 is legal; empty F has no obstruction when d∉R; F={0}, d=1, x=10 passes without reservations but fails if 10 is reserved. No fabricated near-extremal inputs, no independent review.

## NEXT_FLIP

1. Compute the reservoir size profile for the actual anchored objective at relevant scales. Exact oracle gives each candidate's legality without rescanning all pair differences. Distinguish endpoint-touching maxima, disjoint near-maxima, and overlap exclusions.
2. Prove a *profile-forced* scarce-lag count and a quantitative saving on those lags, or prove broad reservoirs to retire bounded-group packing. Either requires the actual forced profile, not a generic Sidon set. Do not use the upper bound on savings as a lower bound.
3. Compare any resulting loss against the exact normalized D-gap, not an arbitrary finite percentage. Joint 1 and Joint 2 remain open, as does growing-arity/global coupling. Formalize the affine-root lemma and relative bound in Lean; lean and lake absent in the current runtime, no exit-0 kernel/axiom receipt claimed.

No Palomar click or external submission; PR only, exact-head CI required. The proof plan was cloned from #45's owner uniqueness, not its certification.
