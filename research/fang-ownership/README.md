# Fang adversarial ownership control — first gate for the uniform ceiling attack

Target (unchanged): exists fixed epsilon>0 and N0 such that for all N>=N0
every integer Sidon subset of [1,N] has size <= sqrt(N)+(2sqrt(2)/3-epsilon)N^(1/4).
The profile D-gap and inverse completeness must both be established.
No grid refinement or new Sidon coefficient is claimed.

Source: Chengyi Fang, Difference constraints, rigidity, and windows for finite
Sidon sets, Dec 10 2026, https://hexagonmath.org/pdf/2612.01079v1,
section 2, Theorems 2.1–2.5. Repository listing explicitly indicates primarily
AI-generated text and no claimed human understanding; paper is an unverified lead.
This note independently checks the finite control and algebra, not the full paper.

## Exact adversarial control

Use the short exact block subfamily following Theorem 2.1:
m blocks, L=m²(m−1)+1, N=mL, K=m². Each block independently chooses m
sites uniformly. Same-block pair probability u=m(m−1)/(L(L−1)) and
different-block probability v=m²/L². Counting gives E R(d)=1−d/L²
for 1<=d<=L, and (N−d)v for L<=d<N, both <=1.
These are expectations; individual samples need not pass the pointwise cap.

m=3,L=19,N=57 gives support member
A={8,11,16,23,26,32,42,45,54}; three marks per block, no nontrivial AP.
Repeated gap 3 has owners (8,11),(23,26),(42,45). With end blocks as
endpoint zones and the central block as bulk, endpoint-to-middle ownership
fails. Repeated difference collision count is 12. At T=19 the triangular
weighted missing count is 65, excess count 65, signed difference deficit 0.
Thus averaging or signed-defect cancellation alone is blind, whereas
pointwise cross-zone ownership detects the violation.

More generally, count pairs of equal-gap owners with one within either
end block and one within an interior block. For d<L, independence gives
expected count 2(m−2)(L−d)^2 u^2. Summing d gives
2(m−2)u² L(L−1)(2L−1)/6 ~ (2/3)m². This counts pairs of owners, not
distinct gaps. It is an expectation, not a uniform per-sample exclusion.

## Stronger control: Fang's AP-free law

Theorem 2.3 uses distinct column residues, an affine randomization mod p,
and a balanced random row partition. For any AP-free column set C of
K elements in [0,p−1] with binom(K,2)>p−1, two distinct positive-gap
pairs must share a difference. AP-freeness implies the pairs are disjoint
(if they meet, they form a three-term AP). With b>=3 and each balanced
row size >=2, choose identity affine map and put one pair in the first
row and the other in an interior row. This is a support member with
cross-zone ownership failure, and all its AP-free properties survive
projection. In Fang's asymptotic law K~sqrt(bp), b→infinity, so the
pigeonhole hypothesis eventually holds. This argument is conditional
on the stated construction's hypotheses; no claim every sample fails.

The replay also instantiates the same affine-row mechanism at a finite
auxiliary parameter p=43046747, b=3, K=11365. A weight-8 binary digit layer
in base 3, dimension 16, has 12870 columns. Pair sums are carry-free and
below p; hence the entire layer is AP-free mod p. It contains a rectangle
of columns [29494,29512,29496,29514]; choose the two gap-2 pairs in end
and interior rows respectively. The exact averaged caps follow from
the two affine endpoint checks using the balanced-row pair probabilities.
This is not the precise asymptotic parameter choice in Theorem 2.3.
The finite support construction is a separate auxiliary test.

## D comparison and ceiling threshold

Fang Theorem 2.5 uses D_F=(k/2-M)_+, where M counts missing multiples qh
for 1<=h<=H. Theorem 2.4 uses S=sum of squares of the first floor(k/2)
missing positive indices h. Neither is the signed triangular deficit.
For a true Sidon set the latter equals weighted missing mass, since
there are no excess multiplicities. For arbitrary sets,
1-R=(1-R)_+-(R-1)_+ exactly; the control exhibits complete cancellation.
The current profile D definition/normalization was not recovered at an
immutable revision, so equality or independence with D is NOT asserted.

If Fang Theorem 2.4 is proved and applicable, q=1 gives
k−sqrt(N) <= 1/sqrt(N) + 4/3^(3/4)*(S/N)^(1/4).
At a sequence approaching gamma=2sqrt(2)/3, this forces
liminf S/N² >= (27/256)*gamma^4 = 1/12.
Conversely a fixed gap S/N² <= 1/12−delta, with delta>0, uniformly on
the inverse-complete near-ceiling profile class, would yield a fixed
coefficient gap by the same inequality. This is a conditional new
scalar test, not an independently certified bound. If inverse completeness
only controls weak limits at a scale that loses individual missing
differences, this implication cannot be used without a moment adapter.

## Verdict and next lemma

The exact pointwise endpoint-vs-middle ownership test distinguishes these
non-Sidon controls. This does not certify the complete cover-zero predicate:
its full pinned implementation was not located; only this necessary
ownership subtest was executed. The law reaches coefficient 1/2, not
the method ceiling 2sqrt(2)/3, so it cannot by itself disprove D-gap or
inverse completeness. Next: recover the exact profile D and cover-zero
statement, test the full predicate at its actual scales, and determine
whether the missing-square threshold is a consequence of inverse
completeness or supplies an additional independent observable.

Lean candidates cover finite witness and pointwise signed decomposition.
Local Lean unavailable; dedicated verification required. No submission.

## Uniform reduction (Lean)

The nine declarations in FangOwnership.lean passed the pinned toolchain and
standard-axiom audit at 2635594dd2386b8218f5819353543e1c7658d344,
[run 48702867937](https://github.com/Svyable/erdos-30/actions/runs/48702867937).
The new UniformCeilingGap.lean pins the exact all-Sidon target using the
repository's IsSidon, a first-half missing-square definition, and the
following independent premises:

1. AnalyticAdapter: for each eta>0 uniformly at large N,
   27*max(0,score-eta)^4 <= 256*moment. Derive this from the source
   theorem with its hypotheses, including the error and cutoff details;
   the source theorem is not yet certified. Prove the rank-filter
   enumeration agrees with Fang's first missing indices.
2. ProfileGap: one delta>0 bounds every valid profile moment by 1/12-delta.
   This is a new moment-specific obligation; not asserted identical to
   the existing profile D-gap.
3. InverseComplete: near-ceiling Sidon instances admit valid profiles
   with the required one-sided moment approximation. Weak convergence
   alone does not imply this; connect to the actual profile class.

The candidate uniform_of_profiles composes all three to the exact
uniform target, with eta=min(delta/4,ceiling/8) and a common N0.
The proof uses the fourth-power factorization and ceiling<=1; no
asymptotic root extraction or compactness is hidden in this final step.
The new difference_pair_unique derives pairwise positive-difference
ownership directly from the actual Sidon predicate. The new module
has a dedicated CI kernel/axiom gate; certification of this revision
is pending. No open premise is discharged by the conditional theorem.
