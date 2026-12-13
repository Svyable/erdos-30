# Two-sided Sidon attack: masked suppression and cyclic band rigidity

Status: research contribution, not a resolution of Erdős #30.
Upper side: unconditional finite theorems in Lean.
Lower side: a written quantitative cyclic-gap argument with a Lean-certified finite four-bin core; the cyclic rank-stability and averaging bridges have not yet been formalized. No literature-priority claim is made.

## 1. Upper side: actual middle marks have a cost

Let A be a Sidon set of integers, E a subset of fixed endpoint marks, and M=A\E.
Write D(E) for the signed, nonzero differences of E. Choose r positive
target lags d_i, each realized by a pair of marks in M. Suppose for every
two distinct targets d,e the actual endpoint differences reserve both
d-e and d+e (the negative of a reserved difference is also reserved).
Then:

    2r <= |M|.
    sum_i d_i + r(r-1) <= r (hi-lo),

where M lies in [lo,hi].

Indeed, if two internal owners share an upper or lower endpoint, the
difference of their other endpoints is ±(d-e). If they share an endpoint
in opposite orientations, the corresponding difference is d+e.
A reserved nonzero difference already has a unique owner pair in E,
contradicting the fact that the two marks in question are in M.
Thus all 2r internal owner marks are distinct. The r upper marks have sum
at most r*hi-r(r-1)/2, and the r lower marks have sum at least
r*lo+r(r-1)/2. Subtracting proves the second inequality.

Lean declarations in HoleTailTransport.lean:
reserved_disjoint_owner, mask_forces_disjoint, allEdgeMarks_nodup,
internal_suppression_capacity, triangular_double, sorted_rank_lower,
rank_lower, rank_upper, masked_span_cost.

For a nonvacuous example, A={0,2,5,14,18,24,25}, E={0,2,5},
M={14,18,24,25}; the two internal lags 4,1 have sum 5 and difference 3
reserved by E. This is a finite obstruction: it does not show that
near-extremal Sidon profiles force a sufficiently large masked family.
In particular cross (endpoint-to-middle) owners are not covered by this
two-middle-mark charge.

## 2. Lower side: quantitative cyclic gap rigidity (written proof)

Theorem. Suppose k >= 10^15, v=k^2-k+1, and C is a k-element cyclic
Sidon set in Z/vZ (each ordered difference between distinct elements
occurs at most once). If G is its largest clockwise gap, then

    G > (3/2 + 10^-13) k.

This strengthens the elementary distinct-gap lower estimate, not
necessarily the best bound in the literature. It is not a claim of
unbounded excess. The constants here are deliberately conservative.

### Rank stability

List the k positive cyclic gaps g_i with sum v. All are distinct.
More generally put S_j(i)=g_i+...+g_(i+j-1), with indices modulo k.
For 1<=j<=15, all 15k values S_j(i) are pairwise distinct: each is
strictly between 0 and v and is the clockwise difference of an ordered
pair of distinct elements of C. The ordered pair recovers i and j,
since j<k. Also sum_i S_j(i)=j*v.

Suppose, for a contradiction, G <= (3/2+delta)k with delta=10^-13.
Put eta=10^-5. In increasing order, write the gaps as g_(j), 1<=j<=k.
The upper rank bound is g_(j)<=G-k+j. Consequently

    G >= (v+k(k-1)/2)/k = 3k/2-3/2+1/k,
    sum_j (G-k+j-g_(j)) <= delta*k^2 + 3k/2.

A gap below (1/2-eta)k has rank slack at least eta*k-1/2,
which is at least eta*k/2. If B counts these bad gaps, then

    B/k <= 2(delta+3/(2k))/eta < 3*10^-8.

For fixed 1<=r<=15, sort the union of the first r cyclic bands
(S_j(i): 1<=j<=r, all i) as z_1<...<z_(rk).
At most B_r=r(r+1)B/2 of these block sums contain a bad gap.
All other sums are >=(1/2-eta)k, so B_r/k < 4*10^-6.
In particular, for j>B_r, distinctness of integer values implies

    z_j >= (1/2-eta)k + j-B_r-1.

Compare with the ideal ordered values y_j=k/2+j. For j<=B_r we use
only z_j>=0. For the rest we use the preceding lower bound. Thus

    k^-2 sum_j (y_j-z_j)_+
       <= r*(eta+B_r/k+1/k) + (B_r/k)*(1/2+B_r/k)
       < 1/4000.

The signed sum sum_j(z_j-y_j) is negative: the actual sum is
v*r(r+1)/2, whereas the ideal sum is k^2*r(r+1)/2+rk/2.
The positive deviation is therefore at most the negative deviation.
We obtain

    k^-2 sum_j |z_j-y_j| < 1/2000.

For every 6-Lipschitz real function F, the normalized sum of F(z_j/k)
differs from its ideal Riemann sum by at most 6/2000. The right-endpoint
Riemann sum of mesh 1/k differs from the integral of F over
[1/2,r+1/2] by at most 6r/k. Hence the combined error is <1/300.
The empty union r=0 has zero error. Subtract two consecutive prefix
estimates with the SAME function F to isolate the r-th band:

    | (1/k) sum_i F(S_r(i)/k)
            - integral_[r-1/2,r+1/2] F(s) ds | < 1/150.

### Four-bin contradiction

Use a circle of circumference 2/3 partitioned into four bins of width
1/6. Independently choose the starting index i uniformly in {0,...,k-1}
and a uniform shift of the bin origin. Place the sixteen points

    X_j = S_j(i)/k - j,  j=0,...,15,  S_0=0,

on that circle. The bin-agreement probability for two positions
separated by x is

    K(x)=max(1-6*dist(x,(2/3)Z),0).

This is a 6-Lipschitz periodic triangular kernel. On [-1/2,1/2]
only its central triangular bump contributes (the adjacent bumps start
at the endpoints and have zero value there); its integral is 1/6.
For each pair j<ell, r=ell-j, the separation has the same distribution
as S_r(i)/k-r by cyclic invariance of the uniform starting index.
Apply the band estimate to F(s)=K(s-r). Each of the 120 unordered
pairs agrees in color with probability <1/6+1/150=13/75.

Yet every coloring of 16 points into four bins has at least 24
same-color unordered pairs (balanced occupancy 4,4,4,4 achieves 24).
This is the exact finite Lean theorem sixteen_four_bins in FourBin.lean.
Linearity of expectation yields an impossibility:

    24 <= expected number of agreements < 120*13/75 = 20.8.

This proves the stated cyclic gap bound.

### Consequence for ordinary Sidon sets

Singer's classical perfect difference sets supply arbitrarily large
k=q+1 in modulus q^2+q+1=k^2-k+1. Rotate each cyclic set to put its
largest gap across the cut; the resulting k marks lie in an integer
interval of length N=v-G+1. Integer equal differences would also be
equal modulo v, so the set is still Sidon. Hence

    h(N)-sqrt(N) >= k-sqrt(N)
                 >= ((5/2+10^-13)*k-2)/(2k).

In particular the written argument gives
limsup_N (h(N)-sqrt(N)) >= 5/4 + 5*10^-14.
The modular construction and rotation are classical; this quantitative
improvement over the elementary distinct-gap route is NOT presented
as an improvement over the best known unconditional lower bound.

The formalized portion of Section 2 is the generic finite rank inequality
(rank_lower, rank_upper in HoleTailTransport.lean) and the sharp four-bin
collision count in FourBin.lean. The cyclic band localization, numerical
stability estimates as applied to arbitrary cyclic sets, and expectation
argument remain written mathematics. No analytic hypothesis is hidden
in either verified kernel.

## 3. Next attacks

- Upper: derive a large masked family from a near-ceiling endpoint profile,
  handle cross owners separately, and compare the required internal span
  with the actual middle-window width.
- Lower: extend from finitely many band ranks to a variable number of bands
  or exploit the exact Singer construction; a fixed positive gap improvement
  alone cannot establish unbounded excess or refute the subpolynomial claim.

## 4. Local certificate and controls

Both Lean modules compiled with -DwarningAsError=true (exit 0).
The nine added HoleTailTransport declarations and six FourBin declarations
printed only standard axioms (or none). The full cyclic-gap theorem is
still written, not an audited Lean declaration.

The exact replay passed in normal and optimized Python mode: 1178
normalized rulers of sizes 4–6 had no nontrivial masked family of size
at least two in the tested interval; the explicit 7-mark witness had one.
This is a caution about the strength of the mask hypothesis, not an
asymptotic existence proof. Independent Singer controls at primes
2,3,5,7,11,17,19,31 passed unique cyclic-band and prefix-sum checks,
with full 15-band discrete bin-origin checks for k>=16.
The enormous-k stability constants were checked using exact rational
arithmetic, not via numerical simulation at that scale.
