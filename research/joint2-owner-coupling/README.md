# Sidon Joint 2: coupled owner locations and sharp four-owner obstruction

Date: 2026-12-12. Status: WRITTEN + COMPUTATIONAL, agent-assisted. No PURE status, novelty, uniform gap, improved coefficient, or FC variant resolution.

## Scan and selection

Parent problem: https://www.erdosproblems.com/30 ; FC statement: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/30.lean ; formal documentation https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/ErdosProblems/%C2%AB30%C2%BB/ . Target here is strictly a supporting lemma for beating 2sqrt(2)/3, not that full open question. The two-joint spec is PR #28, with abstract P and d; no exact geometric Joint 1 force is inherited. The immediately preceding [merged PR #36](https://github.com/Svyable/erdos-30/pull/36), head 70f0d3a4523935129dd809a449c29a8b33e495c5, specifically identifies *joint owner-location cap* as the next flip in research/joint2-threshold/THRESHOLD.md §5.1 (blob d8d74e3c8ae40556702035ac8e6ab647b993b8e0). Per-lag strip/weighted budgets and endpoint cluster floor already studied; no repeat grid tuning. Compare existing Hall-cut adapter in Svyable/unsolved-math-lab research/sidon-three-defect/JOINT2-MIDDLE-RESERVED-CUT.md, blob e0c2719233832d3fe2a32e94f8af2220331b72c2.

Rank: Sidon joint owner coupling (highest current flagship leverage, finite proof effort, no claim of near asymptotic closure); Collatz uniform license (exact surviving progression/edge inputs still need pinning); #153 full certificate closure (matrix data not located in previous PR #38). Selected first. Partial external scan: known residue-class work Lindstrom, "Well Distribution of Sidon Sets in Residue Classes" https://www.sciencedirect.com/science/article/pii/S0022314X97922174 ; recent claimed preprint "Difference constraints, rigidity, and windows for finite Sidon sets" https://hexagonmath.org/2612.01079v1 (landing page inspected via search only, not a full paper audit). Palomar registered exact closed-form Sidon upper bound 000029: https://delphi.science/r/palomar/PALOMAR-2026-12-05-000029 . This is distinct in scope from our finite owner-cap lemma. Registry-wide duplicate and literature audit incomplete, no novelty asserted. General maximum-weight matching and hypergraph encoding are classical.

## Definition-first: geometry, then budget

Let U be a finite set of integers (admissible positions), E ⊆ U a fixed Sidon set of mandatory marks, S any fixed finite set of integer anchors, W a nonnegative integer. Consider any Sidon extension E ⊆ A ⊆ U. E may contain both endpoint clusters. If an earlier method reserves fewer than all E-internal differences, we can reserve all of them because they are necessarily occupied. M=A\E.

For pair p=(x,y) with x<y, put d(p)=y-x, w(p)=#{s in S: s≤x<y≤s+W}. The objective J_mid(A) is the sum of w(p) over pairs in A touching M, with 1≤d(p)≤W. This includes both middle-middle and endpoint-middle pairs; no middle term is charged after the fact. Anchors are fixed in each comparison. If S=A (depends on A), the bound still holds pointwise with S fixed to that A, but a profile-uniform bound must control this dependence.

D={1,...,W}\Delta^+(E). Candidate C_d consists of pairs from U of lag d touching U\E such that E∪{x,y} is Sidon. Zero-weight candidates may be omitted since they contribute nothing. Let v_d=max({0}∪{w(p):p in C_d}). These are restricted singleton caps (no cross-lag coupling yet). Define v_{de} for d≠e to be the maximum of v_d, v_e, and w(p)+w(q) over p∈C_d,q∈C_e such that E∪p∪q is Sidon. Omitting either or both owners is permitted; thus v_{de} handles all possible occupancies, not just full coverage.

Define savings sigma_{de}=v_d+v_e-v_{de}≥0.

## Theorem A — matching-coupled budget (written)

For every Sidon extension A and every matching K on D (a set of disjoint unordered lag pairs),

    J_mid(A) ≤ sum_{d∈D} v_d - sum_{(d,e)∈K} sigma_{de}.

Proof: every actual middle-touching pair of positive weight is in its candidate set; its lag is unspent and unique. For a singleton lag its contribution is ≤v_d. For two matched lags the actual owners, if both present, have Sidon union with E because that union is a subset of A; their combined contribution is ≤v_{de}. If at most one present the same inequality holds by definition. Sum over the partition into matched groups and unmatched singleton lags. Subtract each saving once. Maximize the saving over matchings, obtaining a bound at least as strong as the restricted independent sum. It is strictly stronger whenever any sigma>0. Matching is a reusable certificate: even a nonoptimal matching gives a sound bound, so exact maximum-matching search is not necessary for certification.

This coupling is not a Hall quota cut: individually legal owner locations can be incompatible even when their lags are distinct and unspent. Cross-differences enter through the union Sidon test. A matching never double-counts savings. No exponential full extension search is needed to verify a supplied matching bound; candidate and pair maxima do still require sound upper certificates, or exact enumeration.

## Theorem B — four-owner completeness, and tightness of arity (written)

A set I of candidate owner pairs, at most one per lag, has Sidon union E∪(union of I) iff every subcollection I' of size at most four has Sidon union with E. Necessity is hereditary. Conversely a failure of Sidon is two distinct ordered increasing pairs with equal positive differences. There are at most four distinct witness marks. Each witness mark outside E lies in at least one selected owner pair. Choose one such pair for each outside-E witness mark. At most four pairs suffice, producing a failing subcollection.

Thus a finite hypergraph with forbidden sets of arity at most four, plus distinct-lag constraints, is an exact description of realizability of a *selected* owner collection. The maximum weight of such a collection equals max_A J_mid(A): a real extension yields its positive-weight owner collection; conversely a feasible collection's union with E is an extension and has at least the selected weight by nonnegativity. This statement does not impose a size or near-extremal profile restriction; those constraints need additional exact interfaces. It does not make the optimization easy.

Arity 4 is sharp even with distinct candidate lags. Let E be empty and choose
    (0,100), (1,1000), (10,10000), (11,100000).
Every triple of these owner pairs has Sidon union (verified by integer enumeration in check.py), but the full union has 1-0=11-10=1. Use U equal to their eight endpoints, S={0}, W=100000 to give each pair positive weight. All smaller subcollections pass by heredity. Pairwise or triplewise compatibility cannot certify a general joint owner map. This is a falsifier of the low-arity *relaxation*, not a counterexample to Sidon or to Joint 2. A four-owner witness is a compact local obstruction, not a universal demand-excess certificate.

## Exact replay and diagnostics

Run from this directory:
    python3 check.py
    python3 -O check.py

Both commands executed locally with exit 0 and identical output:
    cases 1240 extensions checked 3628 strict pair savings 250
    fixed-anchor witness: 6 4 3 ((2, 3), (4, 5))
    arbitrary-anchor witness: 20 14 13 ((1, 2), (3, 5), (4, 6))
    four-owner obstruction: all four triples pass, full union fails
    boundary and null controls pass

Cases: all Sidon mandatory sets containing 0 and N, 1≤N≤9, every W=0..N, both S=E and S=E-W. Check every Sidon extension, using exact integers. Duplicate anchor cases (e.g. W=0) are included in count, not independent statistical samples. Explicit checks remain active under -O.

Fixed-anchor witness U={0,...,9}, E=S={0,1,9}, W=5. Spent short lag is 1; v_2,v_3,v_4,v_5=(2,2,1,1). v_23=3 and v_45=1, giving restricted singleton bound 6, coupled bound 4 (one-third reduction), true max 3. Actual extension {0,1,3,9} attains 3. Arbitrary-anchor witness U={0,...,14}, E={0,14}, S={0,1,2,3,7}, W=7 gives 20→14 with true max 13. These demonstrate strict separation on real finite mark geometry; neither is a Joint 1 profile or an asymptotic improvement. Null single-lag support has no saving. Empty width and empty anchor cases produce zero. No randomness or floating arithmetic.

## Reflection and next flip

The earlier cap priced every lag's best location independently. The new cap subtracts incompatible pairs of optima without reusing lag capacity, and the exact four-owner obstruction identifies the maximum arity needed for collision feasibility alone. The clone inherits the owner-uniqueness plan, not Lean status. The hypergraph characterization is an exact wall as well as an interface: full feasibility has not been made easier by renaming it.

Next: given *only* fixed endpoint marks and a rigorously forced profile, find disjoint lag pairs with a uniform sum of savings large enough relative to the profile demand and the existing locgap. Alternatively construct admissible profile-matched candidate maps that satisfy all these coupled caps, then stop this route if it cannot separate. Scale first by examining candidate maxima and the nonzero conflict graph on Bose–Chowla or other explicit Sidon sets without presenting them as near-extremal saturators. The current checker is an exponential small-case oracle; no scaling claim. Actual Joint 1 hypotheses, uniform normalization and demand inequality remain open. No epsilon/defect improvement follows from finite savings. No Lean or lake installed in the current runtime; formalization and standard-axiom audit not run, exact-head CI must be read separately. Same-agent replay only; independent verification pending. No upstream submission or Palomar click.
