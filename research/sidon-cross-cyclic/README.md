# Cyclic Sidon gaps in every period and a finite integer cut

## Current result

Let k ≥ 2·10²⁴ and let f list k distinct marks in increasing order in [0,v). Suppose every ordered nonzero difference has a unique owner modulo v. For both parities and every period, some clockwise gap is strictly greater than

    3 ceil(k/2) + floor(k / 10^24).

Thus the gap is strictly greater than (3/2 + 10⁻²⁴)k. The theorem `sorted_cyclic_gap_any_period` derives the admissible range of v from the hypotheses. The theorem `integer_cut_any_period` produces an injective labelling of k integer marks satisfying `IsSidonSum` in the half-open interval

    [0, v − 3 ceil(k/2) − floor(k / 10^24)).

The case v = k² − k + 1 is included. For this case #85 proposes a larger constant in a written argument. The present contribution is the fully formal finite proof for arbitrary periods, an improvement on the 10⁻⁴⁰ excess and 10⁵⁰ threshold in the even-only proof of #89. No claim of literature priority or solution of Erdős #30.

### Why the period can vary

The full prefix of k−1 bands contains k(k−1) distinct integers in [1,v−1], forcing v ≥ k²−k+1. Under the assumed gap cap, the first band's k distinct gaps sum to v. The upper rank estimate forces the excess E = v−(k²−k+1) to satisfy 10¹³ E ≤ k². For the first r ≤ 15 bands the extra mass is exactly r(r+1)E/2 ≤ k²/(8·10¹⁰). The outlier estimate only uses the lower bound on v.

Center the ideal k ranks at ceil(k/2)−k. For odd k, twelve times their square sum is k³−k and 240 times their fourth-power sum is 3k⁵−10k³+7k. The parity-specific identities feed a common polynomial estimate at scale 3·10⁹ and the same sixteen-point contradiction. The integer cut translates the marks after unwrapping a longest admissible gap. An equal sum of translated marks gives a modular difference collision unless the pairs coincide.

### Earlier packet from #89

The following notes and counts describe the earlier even perfect-period proof and the unchanged bilateral estimate.

# Sidon #30: bilateral owner allocation and full cyclic gap rigidity

**PURE finite Lean results. Not a solution of Erdős #30, not an improvement
of the general upper exponent or a claim of literature priority.**
Stacked on #84. The previous proof of a larger numerical gap in #82
was written; this packet deliberately chooses a smaller constant to
certify the complete cyclic theorem.

## Upper side: actual cross owners join the middle-chain budget

Let A be a finite strong integer Sidon set, E the reserved endpoint
marks, and M the other marks. Suppose M is contained in [lo,hi] and
every e in E is strictly below lo or strictly above hi. Consider r
actual positive difference owners, none of them entirely in E, such that
the difference between every two selected lags is a nonzero difference
of E. No pairwise-sum mask is required.

Split the same list of owners into internal pairs (both marks in M) and
cross pairs. Let c be the number of upper-only internal endpoints after
the common internal upper/lower vertices cancel. A cross pair uses
exactly one endpoint mark. Different cross pairs cannot use the same
endpoint: separation puts that endpoint in the same role in both
pairs; the other two marks would then own an already reserved
difference, violating uniqueness of nonzero difference owners.

Consequently the cross pairs consume distinct actual endpoint marks.
The prior chain theorem and a weighted subset argument give, simultaneously,

    r+c <= |M|+|E|,
    sum(d_i)+c(c-1) <= c*(hi-lo)+sum_{e in E} max(hi-e,e-lo).

The second inequality retains the endpoint locations, rather than
multiplying an independent maximum by the number of requests.
Lean theorem: bilateral_chain_capacity. The supporting classification,
endpoint injection, and per-owner price inequalities are proved.

Genuine mixed control: A={0,1,4,9,11}, E={0,9,11}, M={1,4}.
The selected lags 1 and 3 have a reserved difference of magnitude 2.
The first owner is cross and the second internal. There is no assumed
existence of a large mask in a near-ceiling profile. These bounds are
finite; they do not yet yield a uniform general Sidon coefficient gap.

## Lower side: end-to-end cyclic theorem (not a conditional interface)

**Lean apex: sorted_cyclic_even_gap_rigidity.**

Let k=2n be even, k>=10^50, and v=k^2-k+1. Given any strictly
increasing sorted representatives f(0),...,f(k-1) in [0,v) of a
cyclic Sidon set (the genuine uniqueness of ordered nonzero modular
difference owners), there exists i<k with

    clockwiseGap(f,k,v,i) > 3*n + floor(k / 10^40).

The wrap-around gap is included. This statement has no band
distribution, moment, compactness, asymptotic, or additional
structural hypothesis. The integer gap therefore exceeds
(3/2+10^-40)*k. This is a qualitative positive improvement over
the elementary 3/2 cyclic-gap saturation scale, with an intentionally
tiny explicit constant and a very large threshold.

Proof mechanism (each step is formalized in the same core Lean file):

1. Construct the increasing affine-periodic lift
   p(i)=f(i mod k)+floor(i/k)*v. It agrees with the given marks
   and inherits exactly their modular difference uniqueness.
2. For r<k, the first r clockwise block bands consist of rk
   distinct positive integers. Their exact total is
   r(r+1)v/2 (periodic telescoping).
3. If a positive block sum is below a cutoff m, its first gap
   is below m. Thus the bad-prefix count is at most r times
   the bad-single-gap count (not the earlier quadratic union bound).
4. Under the alleged maximum gap, take d=floor(k/10^16),
   q=floor(k/10^40), m=k/2-d. The upper-rank outlier penalty
   implies 10^20 * (bad single-gap count) <= k.
   For each r<=15 the exact prefix rank slack S and bad count b
   satisfy 10^12*S <= k^2 and 10^12*b <= k.
5. A globally bounded Lipschitz integer test transfers from the
   actual centered band to the ideal consecutive ranks [-k/2,k/2).
   Its error is bounded by
       10^12 * |actual - ideal| <= 3*L*k^2+2*H*k.
   Clip the absolute value at 16k before taking powers 2 and 4;
   clipping is inactive on the actual centered bands and ideal ranks.
   Lipschitz constants and bounds are explicitly proved.
6. The exact integer ideal moments are
       12*S2 = k^3+2k,
       240*S4 = 3k^5+20k^3-8k.
   The resulting fifteen band bounds are
       400*actual S2 >= 33*k^3,
       12000*actual S4 <= 151*k^5.
7. For every starting index take sixteen consecutive centered lift
   points. The finite ensemble pair moments are assembled exactly
   by cyclic reindexing; band r occurs with multiplicity 16-r.
   The certified universal moment inequality from #84 excludes the
   simultaneous band bounds. The final contradiction is 9801>9664.
   No limiting distribution or numerical simulation of large k is used.

This certifies a *weaker constant* than the earlier written candidate
10^-13. The threshold and constants are conservative proof choices.
The general integer Sidon upper bound remains open. A classical
Singer-cut argument would transfer a fixed gap improvement to a
fixed additive lower-margin improvement along that family; that
transfer into the canonical Erdos30.h is NOT part of this packet.
This is not unbounded additive excess and does not contradict the
subpolynomial error conjecture. Novelty relative to the literature
is not asserted.

A kernel-checked nonvacuous control is the cyclic perfect difference
set {0,1,3,9} modulo 13: the three bands partition all twelve positive
residues. The huge-k threshold is handled symbolically by Lean.

## Replay

    lean -DwarningAsError=true research/hole-tail-transport/HoleTailTransport.lean
    python3 -B research/sidon-cross-cyclic/replay.py
    python3 -B -O research/sidon-cross-cyclic/replay.py

Independent exact-head CI is configured with all named audits.

Local pinned Lean 4.35.0-rc2 strict replay: exit 0; 43
new and 123 total named transport axiom reports, standard-only or
axiom-free. No admissions or custom axioms. Both exact Python replay
modes pass: 1178 normalized rulers, 28608 masked families including
3828 mixed families, eight Singer controls with 73 bands/prefixes,
1359 low-count checks, six ensemble identities and exact constants.
