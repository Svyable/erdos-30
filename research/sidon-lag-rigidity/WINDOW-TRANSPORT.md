# Discrete equidistribution transport for the actual Sidon fiber ledger

## Exact finite chain

This packet composes the classical sliding-window argument of Erdős–Freud,
Graham and Cilleruelo with #107's actual triangular bin count; it uses no
measure-theoretic or analytic equidistribution premise. Credit:
J. Cilleruelo, *Gaps in Dense Sidon Sets*, Integers 0 (2000), #A11
(https://math.colgate.edu/~integers/a11/a11.pdf), Lemmas 2.1–2.2;
P. Erdős and R. Freud, *On sums of a Sidon-sequence*, J. Number Theory 38
(1991), 196–205. The new composition concerns the saturated-fiber ledger,
not a first proof of dense Sidon equidistribution.

For A⊆[0,N] Sidon, n=|A|, M=N+1, H≥1, set T=N+H. Each mark a belongs to
the exactly H endpoints t∈[a,a+H−1]. The active count w(t), t∈[0,T−1],
satisfies

  ∑ w = nH,
  ∑ choose(w,2) = ∑_(u<v in A) (H−(v−u))_+,
  ∑ w² ≤ nH+H(H−1).

The last inequality charges each positive old difference once, using
the actual sorted-pair injection from #107. Consequently, writing
μ=nH/T, V=∑(w−μ)², we have

  T V ≤ T[nH+H(H−1)]−(nH)² = B.

For any rational E≥0 with E²≥B, Cauchy yields ∑_{t∈J}w(t)≤|J|μ+E
for every endpoint subset J. An interval I in the mark box is covered by
its extended endpoint interval of length at most |I|+H. Thus, setting

  S=nH/M+E/H,

the actual mark count in any clipped integer interval I satisfies

  n|I|/M−2S ≤ |A∩I| ≤ n|I|/M+S.

The lower inequality is the complement of the interval and its two
boundary intervals. Empty intervals are included.

For any positive difference interval J⊆[1,N], distinct old differences
give the exact owner count

  |D∩J|=∑_{b∈A}|A∩(b+J)|.

Replacing each translate count by its lower interval-discrepancy bound
and exchanging the box count over b and d gives the prefix count
∑_{d∈J}|A∩[0,N−d]|. Applying lower discrepancy to these actual prefixes
a second time proves

  |D∩J| ≥ (n/M)² ∑_{d∈J}(M−d) − 4nS.

Subtracting from the actual integer population proves the unspent interval
upper bound

  |J\D| ≤ ∑_{d∈J} d/M + N|1−n²/M|+4nS.

For K≥1, put j(d)=floor((Kd−1)/N). Its bin i is exactly
[floor(iN/K)+1, floor((i+1)N/K)] and has width at most N/K+1.
The sum of d/M there is at most N(i+1)/K²+1. Writing α_i=(2i+1)/(2K²),
the certified explicit normalized discrepancy is therefore

  m_i≤α_i+δ,
  δ = 1/(2K²)+1/N+|1−n²/M|+4nS/N.

The actual integer bin consumer imports #107 and yields

  F/N² ≤ (K+1)(K²+K+1)/(24K³) + Kδ + K(K+1)δ²/2.

No interval distribution is supplied as a hypothesis. Only an explicit
square-error certificate E is needed. It always exists, and can be
chosen small under near-maximal density.

## Asymptotic consequence (written limiting evaluation)

Suppose n²/N→1. Choose H=floor(N^(3/4)). Then H/N→0 and
(N+H)/(nH)→0. The normalized budget satisfies

 B/(nH)² = (N+H)/(nH)+(N+H)(H−1)/(n²H)−1 → 0.

Choose E≥0 rational with E²≥B and E/(nH)→0 (e.g. integer ceiling of
sqrt(B)). Consequently S/n=H/M+E/(nH)→0. For each fixed K the exact
finite δ tends to 1/(2K²). Taking limsup_N in the kernel-certified
finite inequality and then K→∞ gives limsup F/N²≤1/24. This is sixfold
below the unconditional unrestricted 1/4 cap in the same near-maximal
regime. The limiting evaluation itself is not a Lean declaration in
this packet. The finite discrete transport and actual consumer are.

No new maximal-cardinality bound for Erdős #30, no sharpness claim for
1/24, and no first historical priority claim.
