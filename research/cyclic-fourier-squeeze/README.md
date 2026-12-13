# Cyclic Fourier squeeze — two proof directions

Date: 2026-12-13. Base: 84696efc42cd905cfb5103b13ce218b486c0d199. Scope: actual cyclic perfect difference sets (PDS) and long interval cuts; NOT a proof of the unrestricted Sidon coefficient or Erdős #30. Written arguments below require independent review; finite algebraic supporting declarations are checked separately. No priority or publication claim. Prior work: Singer 1938; the classical cyclic Fourier flatness argument, e.g. https://mathoverflow.net/questions/262063/large-gaps-in-singer-planar-difference-sets ; Fang's December 2026 preprint https://hexagonmath.org/abs/2612.01079v1, §3 (interval count via interval convolutions); repo PR #83 (distinct cyclic gap rank bound and renewal continuation). This branch uses neither the unproved Poisson limit nor the analytic transfer from PR #83. The direct cosine-window argument is independently derived, not an assertion of novelty versus all prior Fourier majorants.

## 1. Lower side: an explicit strict cyclic gap improvement [written]

Claim. For every sufficiently large k, every k-mark cyclic perfect difference set in Z_m with m=k^2-k+1 has largest consecutive cyclic gap G > (3/2+10^-12)k. The argument only needs positive cyclic gaps, their sum m, and distinctness of all ordered proper cyclic block sums. In particular, Singer yields limsup_N (F(N)-sqrt N) >= 5/4+5*10^-13. The constant is deliberately conservative; this is not a proof of unbounded additive excess.

Proof. Assume an unbounded sequence of k with G <= (3/2+delta)k, delta=10^-12. Let g_i be the k clockwise gaps (periodic indexing), and S_j={sum_{ell=0}^{j-1} g_{i+ell}: i in Z_k}. For 1<=j<=7<k, all these positive lengths belong to [1,m-1] and are distinct across all (i,j): they are ordered modular differences between distinct marks, and (start, end) determines (i,j). Thus |S_j|=k, sum S_j=j*m. Put a=ceil(k/2), B_r=[a,a+rk-1] intersect Z, U_r=union_{j<=r} S_j, B_0=U_0=empty. So |U_r|=|B_r|=rk, sum U_r=r(r+1)m/2. Direct calculation gives sum U_r<=sum B_r for k>=2, r>=1. Let l_r=|U_r intersect [0,a-1]|, h_r=|U_r intersect [a+rk,infinity)|.

Rank stability lemma: if finite S,T subsets of nonnegative integers have equal cardinality, T has upper bound b, sum S<=sum T+E, h=|{s in S:s>b}|, and l=|{s in S minus T:s<=b}|, then h^2<=lb+E. Indeed the missing slots V=T minus S have h+l elements. The high outliers H have sum at least h(b+1)+h(h-1)/2, whereas sum V<= (h+l)b-(h+l)(h+l-1)/2. Since all other unmatched elements of S are nonnegative, sum H<=sum V+E. Substitution gives h^2<=lb+E (discard nonnegative hl and l(l-1)/2). Lean declarations high_tail and band_tail formalize the full finite statement.

First band. h_1<=delta*k+1 from G<= (1.5+delta)k and b=a+k-1. Reflect S_1 and B_1 about T=max(G,b); reflected sets are nonnegative, the lower outliers become high and the high outliers become low. The sum error is sum B_1-sum S_1<=k. Apply rank stability with upper bound T-a:
    l_1^2 <= h_1(T-a)+k.
As k->infinity, limsup l_1/k <= sqrt(delta(1+delta)) < 2*10^-6.

Prefix unions (no iterative square-root loss). If a j-block sum is below a then its starting gap is below a, so l_r<=r*l_1. Rank stability with T=B_r and E=0 gives
    h_r^2 <= l_r(a+rk-1).
For 1<=r<=7, limsup h_r/k <= sqrt(7*(7+1/2)*2*10^-6) < .011. Also limsup l_r/k <=14*10^-6. Consequently limsup |U_r symmetric_difference B_r|/k <= 2(.011+.000014) < .025. The single block S_j=U_j minus U_{j-1} differs from the ideal band I_j=B_j minus B_{j-1} in at most the sum of these two symmetric differences; hence limsup |S_j symmetric_difference I_j|/k < .05 for j=1,...,7.

Spectral contradiction. Define
    C_j = (1/k) sum_{d in S_j} cos(3*pi*(d/k-j)).
The grid I_j/k-j is asymptotically uniform on [-1/2,1/2]; its cosine Riemann sum tends to -2/(3*pi). The function is bounded by 1, hence limsup C_j <= -2/(3*pi)+.05 < -1/7 (using pi<22/7). For each cyclic starting index i, put theta_{i,t}= (3*pi/k)*(sum_{ell=0}^{t-1} g_{i+ell}-t*k), t=0,...,7. The identity
    sum_{s,t=0}^7 cos(theta_{i,t}-theta_{i,s})
      = (sum_t cos theta_{i,t})^2+(sum_t sin theta_{i,t})^2 >=0
holds for every i (Lean cosine_gram_nonneg). Average over i; by cyclic reindexing and disjoint block ownership, the result is
    0 <= 8+2*sum_{j=1}^7 (8-j)*C_j.
But the limsup of the right side is strictly less than 8+56*(-1/7)=0, contradiction. This proves the claim.

Rotate a Singer set after its largest gap. Its ordinary integer lift has k marks in N=m-G+1=k^2-k+2-G positions, with N->infinity. Since N<=k^2 for large k,
    k-sqrt N = (k+G-2)/(k+sqrt N)
             >= 5/4+delta/2-1/k.
This proves the stated lower limsup. No claims about all N or the N^(1/4) coefficient lower end.

## 2. Upper side: compact cosine gives <0.928 on long modular cuts [written]

Claim. Let D range over cyclic k-element perfect difference sets with period m=k^2-k+1, k->infinity. If I is any cyclic interval of N consecutive residues, m/2<=N<=m, and K=|D intersect I| (or any subset thereof), then
    limsup (K-sqrt N)/N^(1/4) <= pi*B/4 < 0.928,
where B below is explicit. Uniform over the choice of cut and D. This covers full cuts and deletion of marks in long cuts, not arbitrary integer Sidon sets or all lengths of cuts from a much larger period. In fact the same proof works for periods m=k^2+O(k) and nonprincipal Fourier bound P<=(1+o(1))*sqrt(k), an explicit hypothesis to check before applying to other constructions.

Use F(x)=cos(pi*x) on |x|<=1/2 and 0 outside. In the convention exp(-2*pi*i*xi*x),
    Fhat(xi)=2*cos(pi*xi)/(pi*(1-4*xi^2)),
with removable limits at +/-1/2. Fhat is real, even, continuous and O((1+xi^2)^-1), so Fourier inversion gives integral Fhat=F(0)=1. Negative lobes on the positive axis are (2n-1/2,2n+1/2), n>=1. Write I_n=integral of |Fhat| over that lobe. Set R_n(y)=1/(4*(2n+y)^2-1), y in [-1/2,1/2]. Then
    I_n = (2/pi) integral_0^(1/2) cos(pi*y)*(R_n(y)+R_n(-y)) dy.
Set a=4n-1, b=4n+1, z=4y^2. Partial fractions give
    R_n(y)+R_n(-y) = a/(a^2-z)-b/(b^2-z).
For c>1 and 0<=z<=1, the exact chord error is
    (1-z)/c + z*c/(c^2-1) - c/(c^2-z)
      = z*(1-z)/(c*(c^2-1)*(c^2-z)).
This decreases as c increases, so the difference at a,b lies below the chord joining its values at z=0 and 1. Lean declarations secant_error and paired_secant check this algebra. With theta = 1-8/pi^2,
    integral_0^(1/2) cos(pi*y)dy = 1/pi,
    integral_0^(1/2) 4*y^2*cos(pi*y)dy = theta/pi
(the second by two integrations by parts). Summing the chord endpoints over n:
    sum_n 2/(16n^2-1) = sum_n (1/(4n-1)-1/(4n+1)) = 1-pi/4,
    sum_n [1/(16n^2-8n)+1/(16n^2+8n)]
      = sum_n 1/(2*(4n^2-1)) = 1/4.
The first is the arctan(1) series, the second telescopes. Therefore
    ||Fhat||_1 = 1+4*sum_n I_n <=
      B := 1+(8/pi^2)*[(8/pi^2)*(1-pi/4)+(1-8/pi^2)/4].
The exact rational scalar bound pi*B/4<928/1000 uses 157/50<pi<22/7 and 0<=theta<=1/5. Indeed the bracket is <=(4/5)*(43/200)+(1/5)*(1/4)=111/500. Then pi*B/4 <=11/14+(111/250)/(157/50)=10189/10990<928/1000. No numerical quadrature or optimizer in the proof.

### Transfer to finite modular cuts

For nonprincipal characters of a perfect difference set, |Dhat(n)|=sqrt(k-1): expand its squared modulus and use that each nonzero residue has one ordered owner; the character sum over nonzero residues is -1.

Let H=m-N be the complementary interval size. If H=0 the excess is O(1). Otherwise choose its midpoint x_0 and periodic test
    phi(x)=sum_{ell in Z} F((x-x_0+ell*m)/H).
Choose endpoints half-integrally so the support contains just the H complementary integer residues and no marks of I. Since H<=m/2, 0<=phi<=1 and phi vanishes on I. Its absolutely convergent Fourier series on the circle has nth coefficient (H/m)*Fhat(nH/m)*exp(-2*pi*i*n*x_0/m), by the change of variable in the integral. Put R=k-K. Then R>=sum_{a in D} phi(a), and using Fourier flatness away from multiples of m gives
    R >= (2/pi)*kH/m
         - sqrt(k-1)*(H/m)*sum_{n != 0} |Fhat(nH/m)|
         - k*(H/m)*sum_{ell != 0}|Fhat(ell H)|.
Overcharging multiples of m in the first error is harmless; the second handles those aliases explicitly. Decay gives the alias term O(k/(mH)). Also h*sum_{n!=0}|Fhat(nh)|=O(1) uniformly for 0<h<=1/2, and tends to ||Fhat||_1 as h->0 by Riemann sums with uniform integrable tails.

First, any sequence with nonnegative excess must have H=O(k^(3/2)): indeed k-sqrt m=O(1) and
    K-sqrt N = k-sqrt m+H/(sqrt m+sqrt N)-R.
Since N>=m/2, 1/(sqrt m+sqrt N) <= (1/(1+1/sqrt2)+o(1))/k; this constant is <2/pi. The preceding uniform lower bound R>=(2/pi)*kH/m-O(sqrt k) proves the assertion. If H=o(k^(3/2)), the positive excess coefficient is at most o(1). Otherwise take a subsequence H/k^(3/2)->t>0 bounded. Then H/m->0, H->infinity, and the Fourier error is <=(B+o(1))*sqrt k. Also N^(1/4)~sqrt k and H/(sqrt m+sqrt N)~(t/2)*sqrt k. Thus
    limsup (K-sqrt N)/N^(1/4)
      <= t/2-max(0,2*t/pi-B)
      <= pi*B/4,
because 2/pi>1/2. This proves the uniform restricted bound. For larger modular classes, replace sqrt(k-1) by the explicit P bound; all other assumptions remain. The Fourier inversion, integration, series summation and asymptotic transfer are written mathematics, not Lean declarations here.

## 3. General Sidon bridge and exact wall

For an arbitrary integer Sidon A of size k in [0,N-1] with positive normalized excess, choose the artificial period m=k^2-k+1>N. It need not be modular Sidon. If P=max_{n not divisible by m}|Ahat(n)|, the same empty-arc test gives, along any sequence with normalized excess c>0 and P/sqrt k bounded,
    c <= (pi*B/4)*limsup P/sqrt k.
In particular a ceiling-approaching family cannot have P/sqrt k<=1.01 eventually, since .928*1.01=.93728<2sqrt(2)/3. The needed general bound on a cosine-weighted Fourier average (or a different structural contradiction) is not known; the nonprincipal spectrum is NOT flat for general integer Sidon sets. This pinpoints the missing unrestricted bridge, does not assume it. No new upper bound for general #30.

## 4. Verification labels

Bands.lean: local pinned Lean v4.35.0-rc2 warning-as-error exit 0; high_tail, band_tail, cosine_gram_nonneg standard axioms only. Cosine.lean: local pinned Lean v4.35.0-rc2 warning-as-error exit 0; secant_error, paired_secant and cosine_constant_lt all report [propext, Classical.choice, Quot.sound]. Secant and constant algebra only. check.py replay normal and optimized both exit 0: 12,870 finite rank-tail comparisons, 111 actual perfect cyclic sets, 355 prefix checks, 1,050 exact secant comparisons and rational margins. The cyclic block-sum adapter, analytic Fourier argument, and both asymptotic statements remain written; no sorry-based theorem statement substituted for them. Independent exact-head CI separate. No Palomar or FC submission. Exact finite replay and analytical diagnostic are distinguished; no numerical inference used in either written proof.
