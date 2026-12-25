# Diameter-sensitive saturation ledger

## Exact theorem and scope

The unbounded sharpness construction in PR #106 is lacunary. This packet
uses the actual `admissiblePairs` and `unspentSaturatedCenters` interfaces
of #105/#106. For any Sidon set A in [0,N], an admissible record consists
of an old sorted owner (u,v) and its complementary sorted owner (c,e).
Let d=v-u, h=e-c. The prescribed center is y=(c+e-d)/2.
Its two complementary lags are q=|d-h|/2 and p=(d+h)/2, both positive
integers, both globally unspent. The parity hypothesis is explicit in
`translationPairs` and the inequality d≠h follows from Sidon uniqueness.
Moreover p+q=max(d,h)≤N. Given (q,p) and the bit d<h, recover d,h and then
their unique owners. This gives a genuine injection, not a shadow count.

Thus the total actual fiber count F is at most twice the number of
sorted distinct unspent positive lag pairs summing to at most N.
Let U=N-choose(n,2), where n=|A|. Let a,b be the numbers of old marks in
the two integer halves. At least choose(a,2)+choose(b,2) different old
differences are at most floor(N/2). All remaining unspent lags longer
than N/2 cannot pair together. Consequently

F ≤ 2 [ choose(U,2) - choose(U-S,2) ],
S = floor(N/2)-choose(a,2)-choose(b,2),

with natural-number subtraction. Balance a,b to remove the population
split: B=choose(n,2)-floor(n/2) ceil(n/2), S≤floor(N/2)-B, giving the
density-only formula. When n/√N→1, U/N→1/2 and the optimized S/N→1/4, so
the finite theorem gives F≤(3/16+o(1))N² instead of the unrestricted
6 choose(n,4)=(1/4+o(1))N². This is not a new bound on the Erdős #30
maximum-cardinality coefficient.

## Finer triangular tariff and the external analytic input

For K≥1 and 1≤p≤N define binIndex(p)=floor((Kp−1)/N). This assigns p/N
to a right-closed equal-width bin. The endpoint rule p+q≤N implies
binIndex(p)+binIndex(q)<K. Reversing the sorted pair gives a disjoint
second ordered pair, so F is bounded above by the actual triangular
product of unspent bin populations (including diagonal pairs as an
upper bound).

Write normalized ideal bin mass α_i=(2i+1)/(2K²), i=0,...,K−1. Under
nonnegative actual normalized masses m_i≤α_i+δ, the triangular product
is at most

 (K+1)(K²+K+1)/(24K³) + Kδ + K(K+1)δ²/2.

The first term is the exact polynomial grid sum. Cross terms are
bounded by their full-square sum Kδ, since ∑α_i=1/2; the δ² contribution
uses the exact triangular cell count. The ideal term includes the
boundary: no silent limit interchange.

The analytically stronger asymptotic transport is classical input plus
this encoding, **written only, not yet kernel-certified**. The precise
source is J. Cilleruelo, *Gaps in Dense Sidon Sets*, Integers 0 (2000)
#A11, Theorem 1.1
(https://math.colgate.edu/~integers/a11/a11.pdf), which covers all
A⊂[1,N] with n=√N-L, not merely maximum-cardinality sets. It gives
interval error at most

52 N^(1/4) (1+sqrt(c) N^(1/8)) (1+sqrt(max(L,0)) N^(-1/8))

for intervals of length cN. The older Erdős–Freud theorem, quoted there
as Theorem A, gives interval equidistribution for n~√N directly
(*On sums of a Sidon-sequence*, J. Number Theory 38 (1991), 196–205).
For A⊂[0,N], shift/round interval endpoints in [1,N+1]; the normalization
change and endpoint count are negligible. In particular the normalized
empirical mark measure µ has interval discrepancy ε=o(1).

For 0≤s<t≤1, by difference uniqueness, the D-bin population divided by
n² equals the µ×µ measure of s<x−y≤t. Conditional on y, replacing µ in
the x coordinate by Lebesgue measure costs at most ε. The remaining
clipped interval length is a decreasing function of y with variation
at most 1, so replacing µ in the y coordinate by Lebesgue costs at most
ε (layer-cake superlevel intervals). The resulting exact integral is
∫_s^t(1−x) dx. Subtract from the integer population, with rounding
error ≤1, to get the U-bin estimate

|m_i−α_i|≤δ = 1/N + |n²/N−1| + 2(n²/N)ε.

For n~√N, δ→0. First take N→∞ at fixed K, then K→∞; equivalently pick
K slowly growing with Kδ→0. The resulting rigorous written bound is
limsup F/N²≤1/24. This is six times smaller than the unrestricted sparse
upper cap; it is not a sharpness or a new theorem about the leading
asymptotic of maximal Sidon sets. The equidistribution-to-bin analytic
bridge is not part of the Lean claims; the finite consumer explicitly
takes actual bin-mass inequalities as hypotheses.

## Controls and attribution

A={0,1,6,8,18,21}, N=21: n=6, unrestricted 90, actual F=6, actual
sum-admissible pair count 5 (tariff 10), short/long tariff 18,
half-population tariff 24. Distinct measures are not silently
identified with the set's population. All proofs reuse owner recovery,
translation admissibility and actual global ledger #103–#106. No
historical novelty claim without specialist review; no FC or registry
submission.