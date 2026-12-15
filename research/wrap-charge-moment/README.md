# Both-front Sidon attack: signed wrap charge and cubic empty-window certificate

Date: 2026-12-13. Stacked on cyclic Fourier squeeze PR #85, head e94036c8e35f367a66c098cd16d07b5075603437, to preserve its explicit compact-cosine argument. Prior status not inherited: the analytic estimates in #85 are written proofs, not end-to-end Lean. Scope: unrestricted coefficient still open; neither the conditional construction conclusion nor the restricted asymptotic upper bound is claimed as a certified resolution. No priority claim.

Current external baseline: https://teorth.github.io/optimizationproblems/constants/5a.html (accessed Dec 13): Singer lower 0, Umaru upper 2sqrt(2)/3. Fugsukjit https://aixiv.online/abs/2611.00535 (Nov 4) reduces unbounded additive excess to all fixed factorial moments for dilated Singer sets; only limited ratio cases and the second moment are established there. The recent survey https://doi.org/10.1112/jlms.70702 confirms that unbounded additive excess remains open. Fang https://hexagonmath.org/abs/2612.01079v1 addresses cyclic cuts, embedding restrictions and averaged-law limitations. We do not claim novelty against all these results.

## Upper front: exact modular defect ledger [finite Lean plus written Fourier adapter]

Let A be an ordinary integer Sidon set, k marks in [0,N-1]. Use m=k(k-1)+1, require N<=m (automatic eventually along any subsequence with positive limiting fourth-root excess). Let D be the positive difference set, contained in I=[1,m-1]. Then 2|D|=m-1. For d in I the ordered modular difference count is
 r(d) = 1_D(d)+1_D(m-d).
Indeed b-a lies strictly between -m and m, so any representative d can arise only as d or d-m. Ordinary difference uniqueness gives at most one owner of each signed value. Put B=D intersect (m-D), H=I minus (D union (m-D)). Cardinal balance gives |B|=|H|. The signed defect r(d)-1 is exactly 1_B(d)-1_H(d). Lean verifies residue_cases, holes_card_eq_doubles, and charge_identity for arbitrary real weights. The ordinary Sidon cardinal input is the standard distinct-positive-difference count, not a modular hypothesis.

For n not divisible by m the exact finite character identity is
 |Ahat(n)|^2 = k-1 + sum_{d in B} exp(2pi i nd/m) - sum_{d in H} exp(2pi i nd/m).
This is real because B,H are reflection symmetric. Proof: expand the squared modulus, group by d, and subtract the sum of all nonprincipal roots (-1). In particular P^2<=k-1+2|B| for the maximum nonprincipal Fourier amplitude P.

Use the written compact-cosine argument in #85 with test f supported on an empty arc of length G=m-N. On positive limiting coefficient c, k~sqrt N, G/k^(3/2)->2c. Its Fourier L1 bound satisfies pi*||fhat||_1/4 < .928. The periodic test vanishes on A, and its mean is (2/pi)G/m. The nonprincipal errors are at most (||fhat||_1+o(1))*P by Riemann summation; alias frequencies n divisible by m contribute O(k/(mG)), by quadratic decay. Thus
 c <= .928*limsup P/sqrt(k).
For any family with limsup |B|/k<=rho<infinity this gives c<=.928*sqrt(1+2rho); c<=0 is trivial. In particular if rho<=1/64, c<=.928 sqrt(33/32)=.9423884549...<2sqrt(2)/3. collision_margin checks the exact squared inequality. This extends the restricted improvement from perfectly flat modular cuts to actual integer Sidon sets with a small count of complementary collisions at their own artificial period. No near-modularity is assumed for general Sidon sets. For a sequence reaching the ceiling, the argument implies liminf |B|/k >= ( (8/9)/(.928^2) -1)/2 = 487/30276 > 1/64. This is a necessary obstruction, not a bound on arbitrary Sidon sets.

### Sharper location-sensitive charge (not just count) [written]

For the same test let w_n=(G/m)|fhat(nG/m)| for integers n not divisible by m, and K_G(d)=sum_n w_n cos(2pi nd/m). Series absolutely convergent. Set X_n=|Ahat(n)|/sqrt(k-1). Empty-arc test gives liminf sum_n w_n X_n >= 4c/pi on a convergent positive-coefficient subsequence, and limsup sum_n w_n <= 4*.928/pi. The inequality X^2-1>=2(X-1), weighted by nonnegative w_n, proves
 liminf (sum_{d in B} K_G(d)-sum_{d in H} K_G(d))/(k-1)
    >= (8/pi)(c-.928).
The finite weighted_tangent declaration proves the algebra for any finite weights; the absolutely convergent series transfer is written only. At c=2sqrt(2)/3 the right side exceeds .0377. This yields a concrete SIGNED, location-dependent requirement on every ceiling-approaching set. Large collision count alone does not imply positive signed charge. Next upper flip: bound this signed charge by less than .0377 on the near-ceiling profile, using actual wrap ownership and missing differences, or construct a profile-compatible signed ledger with the required charge. A generic count of collisions cannot be silently substituted. All analytic transfers still need review and formalization.

## Lower front: cubic certificate and exact third-moment target [finite Lean]

Let D be a k-element cyclic perfect difference set of period m=k(k-1)+1. For any window of h consecutive residues (1<=h<m), let X_t be its occupancy under uniform translation t. Exact finite first moments:
 sum_t X_t=k*h,
 sum_t X_t(X_t-1)=h(h-1).
The second follows by choosing an ordered pair of distinct window offsets: its nonzero residue difference has exactly one owner, hence exactly one matching translate. These statements remain exact after averaging over any dilates by units. No independence assumption.

For any nonnegative integer x and positive integer a,
 (1-x)(x-a)(x-a-1) <= a(a+1) 1_{x=0}.
For x>=1 the last two factors have nonnegative product because a,a+1 are adjacent integers; the first factor is nonpositive. For x=0 equality. Lean verifies cubic_minorant and the summed certificate at a=3 (empty_window_budget), equivalent to
 12 Pr(X=0) >= 12-12 E X+5 E(X)_2-E(X)_3.
This is stronger than order-three Bonferroni near mean 1.9; no tail assumptions. For h=floor(1.9k) one has EX->1.9, E(X)_2->3.61, so no empty window would imply E(X)_3 >= 7.25+o(1). A uniform upper bound E(X)_3<=7 eventually on an infinite family (or a dilate/translation ensemble for each member of it) instead yields positive empty-window probability: for large k, EX<=1.91, E(X)_2>=3.6, E(X)_3<=7, giving numerator >=.08. Lean proves the exact scalar certificate empty_from_moments. Cutting at an empty window gives a gap at least h+1 and an interval of length <=m-h, so limsup (F(N)-sqrt N) >=(1+1.9)/2=1.45. This last conclusion is CONDITIONAL on the unproved third-moment estimate; no unbounded additive excess or positive fourth-root coefficient is claimed. A third-moment proof for a single family would suffice, instead of the full Poisson theorem.

## Controls

check.py derives from the repo's own PR #83 Singer generator (exact field arithmetic) and adds independent exact integer checks. Normal and optimized runs both exit 0. All Sidon subsets of [0,11] that fit their artificial period: 301 cases, including 198 nonzero modular collision ledgers, exact residue count and signed weights. Ten primes 3,5,7,11,17,23,31,43,61,83: all unit dilates for the first six, 32 deterministic sampled unit dilates for each remaining prime. 1088 total, 810 positive cubic certificates at h=floor(1.9k), 260 actual empty windows not certified by the cubic, 18 no empty window. Exact first two moments verified on every ensemble. These finite controls do not imply the uniform third-moment estimate. Numerical check of collision margin uses rational arithmetic.

Next lower flip: prove the third factorial moment bound by aggregating actual ratio-orbit counts, with a uniform error in the moving window of length 1.9k. Do not infer uniformity from a fixed-ratio Weil estimate or the finite replay.

Certification: the finite Lean source and strict local receipts are separate from the written Fourier and Singer-moment asymptotic transfers. No FC/Palomar submission, no general coefficient claim. CI pins the PR head.
