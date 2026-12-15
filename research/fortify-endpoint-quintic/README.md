# Sidon #30 — fortify actual endpoint charge and quintic windows

December 13, 2026. Stacked on PR #87 at b5d892fcf15aa79ad5ea9144b36575976ea6fac6. The parent provides written Fourier asymptotic estimates and Lean finite signed-charge algebra; no analytic proof status is inherited. Parent PR #85 was merged before this branch was opened. No full Erdős #30 or unrestricted coefficient claim, no priority assertion, no registry submission.

## Upper front: exact finite location-sensitive bridge

Let A be a finite genuine integer Sidon set in [0,n], and D its set of positive differences. Let m>n, G=m-n. For any cutoff T<m and real signed weight w, put

    chi(d) = 1_D(d) + 1_D(m-d) - 1,
    H_T = {1<=d<=T : d not in D},
    P_T = {(a,b) in A^2 : a<b, 1<=G+a+(n-b)<=T}.

Then, exactly,

    sum_{d=1}^T w(d) chi(d)
      = sum_{(a,b) in P_T} w(G+a+(n-b)) - sum_{d in H_T} w(d).

Proof: positive difference uniqueness identifies each realized m-d with precisely one ordered pair. The contribution 1_D(d)-1 is the ordinary short-hole indicator with a minus sign. This proof is not a pair-count approximation and does not impose modular Sidon uniqueness.

Every pair in P_T lies in the endpoint strips a<=T-G and n-b<=T-G. Conversely a pair in these strips satisfying the displayed lag bounds automatically has a<b since T<m. Thus the first sum is exactly a filtered endpoint convolution, with no assumptions on comparable microscopic endpoint widths. Below G the wrap-pair sum vanishes, leaving precisely minus the weighted ordinary missing-lag mass. If m=2T+1 is odd and w(m-d)=w(d), the FULL signed charge on 1..m-1 is twice the same half-ledger.

Lean file Fortify.lean proves the genuine sum-Sidon-to-positive-lag injection, local_charge, wrap_endpoint, wrap_pairs_endpoint, endpoint_charge, charge_before_gap, fold_charge and folded_local_charge. All statements are finite and unconditional with their natural explicit hypotheses. The endpoint charge is stronger than the preceding cardinal balance of holes and doubled residues. No external donor code copied; this is an extension of the parent ledger.

### Exact remaining scale transfer

For the artificial period m=k(k-1)+1, k~sqrt(N), let n=N-1 and M~sqrt(2)N^(3/4), so G/M->4/3 on a ceiling-approaching family. The compact cosine argument in #87 requires the full signed kernel charge divided by k to be >= (8/pi)(2sqrt(2)/3-.928), about .0377109. It is not enough to bound the number of doubled residues.

The finite folded_local_charge theorem gives a single signed quantity on the SAME A. In the notation of #83, if its written renewal continuation and endpoint profile transfers hold, then at bounded t=d/M the rescaled reflected supply is the convolution of the two endpoint measures, translated by G/M, whereas ordinary short-hole counts come from the derivative of Q_N. Specifically, under the claimed equality profile the formal candidate half-ledger measure is

    (1/2) (dU*dU)(t-4/3) - U(t-1) dt,

where U is zero on negative inputs and dU includes its mass 1 at zero. The convolution term is supported on t>=4/3. This expression is conditional on the unproved inverse/analytic transfer, not a proved limit of actual Sidon sets. A preliminary floating-point convolution and Fourier quadrature (not interval-certified) through t=3,5,10,20 suggests the cosine charge is around .066 after doubling. The current necessary threshold is .0377109, so the diagnostic does NOT support a contradiction from that particular weight and formal profile alone. It is not a falsifier of a uniform bound on actual sets: no actual near-ceiling family or uniform tail estimate is supplied. Do not treat the diagnostic as a theorem.

The exact tail beyond any fixed multiple of M must be controlled uniformly on the signed difference of the two measures, not by separately approximating growing positive and negative masses. This is the new scale obligation. If the profile/charge route is compatible, the next spectral test must retain phase or higher-order ownership rather than tuning a count-only bound. The full analytic Fourier and inverse-profile arguments still need independent review; the present Lean file does not import them.

## Lower front: degree-five empty-window certificate

Let X be any nonnegative integer count. Adjacent integral roots imply

    (1-X)(X-3)(X-4)(X-7)(X-8) <= 672 * 1_{X=0}.

For X>=1 both adjacent-root products are nonnegative and 1-X<=0; for X=0 there is equality. Expanding in falling factorials (X)_r gives exactly

    672 - 672 X + 306 (X)_2 - 82 (X)_3 + 13 (X)_4 - (X)_5.

Lean proves the pointwise minorant, polynomial expansion, and the summed inequality for any finite ensemble of integer counts. In normalized moment notation mu=E X, f_j=E(X)_j, p0=Pr(X=0),

    672 p0 >= 672-672 mu+306 f2-82 f3+13 f4-f5.

Lean further certifies that the one-sided estimates

    mu<=3.001, f2>=8.999, f3<=27.01, f4>=80.99, f5<=243.01

imply p0>=1/200. At exact Poisson moments of mean 3 the numerator is 6, yielding p0>=1/112. Neither a Poisson assumption nor an independence assumption is made in the finite theorem.

Apply this to translations (and optionally unit dilations) of a k-element Singer perfect cyclic difference set in period m=k(k-1)+1 with h=floor(3k). The first two factorial moments are exact kh/m and h(h-1)/m, which converge to 3 and 9. To use the certificate it remains to prove the stated uniform one-sided bounds on moments 3,4,5 along an unbounded family. Then some interval of length h is empty, so the rotated integer Sidon cut fits into N<=m-h. Since k+sqrt(N)<=2k for large k, k-sqrt(N)>=(k-1+h)/(2k)->2. Consequently the conditional conclusion is limsup(F(N)-sqrt(N))>=2. This improves the conditional additive target 1.45 in #87 but requires two more moment bounds. It is not a proof of unbounded additive excess. The cubic third-moment route remains the nearer target.

Falsifier: first two factorial moments alone cannot prove the h~3k gap: the probability law on {1,3,5} with respective weights {3/8,1/4,3/8} has E X=3, E(X)_2=9, and no zero. This is a relaxed occupancy law, not a Singer realization.

## Exact replay

replay.py imports the existing finite-field Singer generator from the stacked parent, rather than copying it. Normal and optimized Python runs both exit 0.

- 31,105 local cutoff tests, 35,088 endpoint-owner incidences, 1,393 symmetric odd-period fold checks, and a non-Sidon falsifier for the unique-owner identity.
- Integer polynomial checks x=0..999, exact rational moment-margin check and the no-empty two-moment law.
- 1,088 genuine Singer dilates, same ten primes and deterministic sampling policy as #87, at h=min(3k,m-1): 373 positive quintic certificates, 322 additional actual empty windows not certified, 393 no-empty windows. These finite checks are not evidence of uniform moment estimates.

## Certification

Run lake env lean -DwarningAsError=true research/fortify-endpoint-quintic/Fortify.lean and both Python modes. The exact-head CI gate audits named declarations against propext, Classical.choice, Quot.sound; no proof placeholders or native evaluation. Local and CI receipts reported separately. Upper charge identity and lower polynomial certificate are finite unconditional mathematics; the asymptotic Fourier obstruction, renewal transfer, and Singer moment estimates are NOT discharged. No general coefficient gain, no unbounded excess, no submission.
