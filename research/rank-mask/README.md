# Width-independent rank-mask obstruction (Dec 13)

Target: strictly beat 2 sqrt(2)/3 uniformly for actual integer Sidon sets. No coefficient improvement or full Erdős #30 resolution claimed. Base 84696efc42cd905cfb5103b13ce218b486c0d199. Donor: Umaru's registered finite-sidon-upper-bound at d0fed5eb17a0426516170aabfd993b93ab1614cd, and the repo's leapfrog2 classification, width-tail and reflected-wedge files. We do not rely on a claim of optimality of vector-valued smoothing, which is not part of Umaru's registered Lean result. This is an independently derived finite supporting inequality; literature-wide novelty audit incomplete.

## Exact inequality [written, with Lean-certified row core and aggregation]

Let L,R be the left endpoint cluster and the reflected right endpoint cluster of a Sidon set, rebased to nonnegative integers. More generally require each color to satisfy unordered sum uniqueness (including diagonal), and cross sums L+R to have unique ordered representations. These hypotheses hold for the two reflected clusters of a genuine Sidon set: internal Sidon is affine-invariant and equality of reflected cross sums is equality of two original signed endpoint-to-endpoint differences. Do not assume the rebased union itself is Sidon.

Let m=min(|L|,|R|), D=positive internal differences of L or R, S=positive sums x+y with 0<x<y in the same color. Then
    2|S minus D| >= sum_{j>=0} max(m-2-3j,0).
In particular 12|S minus D| >= (max(m-2,0))^2.

Proof: fix a row y in color C, with x positive and smaller in C. If x+y is an internal difference u-v in color B, then u>y, since x>0 and v>=0. For fixed y,u, x+v=u-y. If B=C, sum-Sidon allows at most two ordered solutions; for the other color cross-sum injectivity allows at most one. Consequently the number of clear row slots is at least
  |{0<x<y:x in C}| - 2|{u in C:u>y}| - |{u in other color:u>y}|.
Sort the tagged (coordinate,color) marks of both colors in descending coordinate order, breaking ties arbitrarily. For zero-based row rank j there are at most j strictly larger marks in both colors together. The row has at least m-2 minus its same-color upper count positive smaller marks (one self and at most one zero excluded; for y=0 the bound is nonpositive). Hence its clear count is at least max(m-2-3j,0). Rows within one color use disjoint sum slots by Sidon uniqueness and x<y. Across colors each slot is counted at most twice. Sum the row inequalities and compare the decreasing nonnegative arithmetic sum to the integral from 0 to max(m-2,0)/3. This proves the claimed inequality. The rank sorting/integration assembly and affine adapter are written, not yet Lean declarations; Lean proves the row bound and exact disjoint-row aggregation. No geometric scale or comparable cluster-width hypothesis.

## The next actual owner constraint [Lean]

Fix a sum row y in a left cluster with x,z distinct row marks, and two middle owners (v,u),(w,t) of x+y,z+y respectively. All four owner marks lie outside the row cluster. If v=w, then u-t=x-z; if u=t, then w-v=x-z. Each violates signed difference uniqueness in the ambient Sidon set. Hence v != w and u != t. Each row's occupied clear slots induce a partial injection from lower to upper middle marks; this is not a claim of vertex-disjointness of the undirected edges. For a reflected right row apply the same argument after reflecting the whole ambient set. The theorem middle_row_matching formalizes this statement.

## Scale transfer [conditional, written]

Use Umaru's M~sqrt(2)N^(3/4), k~sqrt(N). Suppose inverse completeness supplies two actual endpoint clusters each with (1/sqrt(2)+o(1))N^(1/4) marks and diameter w=o(M), and all but o(k) positive lags <=2w are occupied. Then at least (1/24-o(1))k structured clear slots in S are occupied by non-internal owners. If the clusters contain their whole microscopic atoms so that there are o(N^(1/4)) remaining marks within 2w of either cluster, endpoint-middle owners spend only o(k) such lags (long cross-endpoint lags excluded for large N). Thus at least (1/24-o(1))k clear slots are specifically middle-middle owners. These hypotheses are NOT supplied by this finite theorem; the conclusion does not follow from arbitrary weak convergence alone. The rank bound is uniform even if w/k is unbounded. It is a lower bound on middle demand, not yet a contradiction.

To beat the coefficient, rule out that demand using the joint row-matching / middle rank profile at the same width, or show that the residual squared L2 energy is large. For example, an upper bound (1/24-delta)k on the number of realized clear slots, including all possible non-internal owners, for fixed delta>0 on the near-ceiling profile would force delta*k+o(k) actual missing lags. The kernel G(d/M) tends uniformly to 4/3 over these slots, giving missing smoothing energy >= (8/3 delta-o(1))kM and hence a fixed coefficient gain. The missing upper bound is open; simply counting possible middle owners is far too loose. The full two-joint inverse adapter also remains open as stated in the classification.

## Verification

Pinned Lean v4.35.0-rc2, compatible cached Mathlib; local warning-as-error exit 0. Axiom reports for hit_le_two, hit_le_one, clear_row_bound, clearSlots_aggregate, middle_row_matching each [propext, Classical.choice, Quot.sound]. No admissions or native computation. Full exact-head CI separate. 

check.py: all 1,578 ordered nonempty endpoint partitions of Sidon subsets of [0,12], 5,744 row checks; four signed quadratic ruler controls with m=5,21,50,99 yield clear counts 12,369,2130,8704, guaranteed integer counts 2,35,204,809. Counts are exact finite arithmetic, not near-extremal evidence. The controls are not new constructions. No submission to FC, Palomar or Tao.
