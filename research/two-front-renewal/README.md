# Two-front breakthrough hunt: renewal continuation and cyclic cuts

Date 2026-12-13. Base 84696efc42cd905cfb5103b13ce218b486c0d199.
Status: written asymptotic argument requiring independent review; Lean finite and scalar interfaces; exact finite construction replay. Not a general coefficient improvement or full Erdős #30 resolution. No priority claim. Donor: Nakamoto Umaru, finite-sidon-upper-bound commit d0fed5eb17a0426516170aabfd993b93ab1614cd, Apache-2.0, Palomar PALOMAR-2026-12-05-000029. Uses his proved renewal and smoothing identities; no code copied. Compare existing leapfrog2 classification's first-moment lambda=0 and wrap-ownership. This approach propagates the actual L2 equality residual beyond the optimal smoothing width, rather than assuming an inverse profile determines actual lag counts.

## 1. Setup and exact residual bound

Let A be a genuine integer Sidon subset of [0,N-1], k=|A|, q=N^(1/4), M=floor(sqrt(2)*q^3), R=(N-1)/M, alpha=M/q^2, c=(k-q^2)/q, C=2sqrt(2)/3. Assume c bounded. Write Z_r(u) for the number of a in A with M(u-r)<a<=Mu. Changing endpoints on finitely many x does not affect integrals. Put
    W_r(u) = (U(u)-U(u-r)+U(R+r-u)-U(R-u))/2-r,
where U is the donor's renewal function, zero for negative x.
Define e_r=||Z_r/alpha-W_r||_{L2(R)} in scaled coordinate u (whole real line).
U(x)=2x+2/3+O(2^-x), so the tails of W_r outside [0,R+r] contribute O(2^-2R), uniformly for bounded r.

For 0<=r<=1, shift the centered donor boxcar coordinate x/M by -(1-r)/2; its S_r and w_r become Z_r and W_r. The original integration interval contains [0,R+r] and its omitted tails are exponentially small. The donor proves
 <S,w>=kM,
 ||S||^2 <= M^2+(4/3)(k-1)M+1/3,
 ||w||^2 <= N-1+(2/3)M+o(M),
with weight 4r dr dx. Expanding ||S-alpha*w||^2 and dividing by M*alpha^2 yields
    integral_0^1 4r e_r^2 dr <= sqrt(2)(C-c)+o(1).             (1)
Indeed the numerator at q^5 scale is 4(C-c)q^5+o(q^5), the denominator 2sqrt(2)q^5+o(q^5). Errors uniform for bounded c. No inverse theorem invoked.

Exact addition (up to a.e. boundary conventions) for both Z and W:
    Z_(r+s)(u)=Z_r(u)+Z_s(u-r),
    W_(r+s)(u)=W_r(u)+W_s(u-r).
The second follows by writing W_r=P(u)-P(u-r), P(u)=(U(u)-U(R-u))/2-u. Thus e_(r+s)<=e_r+e_s, in particular e_t<=2e_(t/2). This is the bridge beyond width M. Lean proves the finite window split and primitive-difference addition.

## 2. Renewal variance beyond width 1 [written]

Set f(x)=U(x)-2x-2/3 on x>=0, g(x)=U(x)-U(x-1), h(x)=g(x)-2=f'(x) a.e. on x>0. Donor gives exponential decay of f,h and U's renewal equation U(x)-integral_(x-1)^x U=1 for x>=1. U(0)=1, U(x)=e^x for 0<=x<1, g has downward jump 1 at x=1 and is otherwise continuous on (0,infinity). Define J(t)=integral_0^infty h(x)h(x+t) dx, t>=0.

Claim J(t)=f(t) for t>=0. For 0<t<1, differentiate after splitting at x=1-t, using g'=g-g(.-1) a.e. and the moving jump:
 J'(t)=J(t)-J(1-t)+2 integral_0^(1-t) h(x) dx-h(1-t)
      =J(t)-J(1-t)+e^(1-t)-4(1-t).
Here the integral of h is U(a)-1-2a. The same equation holds for f on (0,1) by direct substitution f(t)=e^t-2t-2/3. Thus K=J-f obeys K'(t)=K(t)-K(1-t); the derivative of K(t)-K(1-t) is zero, and its value at t=1/2 is zero. K is constant on [0,1] by continuity. For t>1, h(t)=integral_(t-1)^t h(s) ds (differentiate the donor renewal equation, or integrate h and use g=U(t)-U(t-1)). Consequently J(t)=integral_(t-1)^t J(s) ds by Fubini, and f satisfies this same homogeneous equation. The constant K on [0,1] extends by solving K'=K-K(t-1) on successive unit intervals. Both J and f tend to zero, hence the constant is zero. All differentiation and Fubini are justified by exponential bounds and piecewise differentiability, including the single jump term. This analytic proof is written only.

Let
 p_t(u)=(U(u)-U(u-t))/2-t (u>=0),
 V(t)=2 integral_0^infty p_t(u)^2 du,
 B(t)=integral_0^infty f(u+t)f(u) du.
Split the integral at u=t, expand squares:
 V(t)=1/2 integral_0^t (2u+2/3-2t)^2 du
      +integral_0^t (2u+2/3-2t) f(u) du+B(0)-B(t).
Integration by parts gives B''(t)=-h(t)f(0)-J(t) a.e.
Consequently V''(t)=4t-4/3+(2/3)h(t)-2f(t)-B''(t)
                 =6t-8/3-U(t-1),
using f(0)=1/3 and J=f. Also V(0)=0 and V'(0+)=1/2 (B'(0+)=-f(0)^2/2). V' is continuous at 1: U continuous at positive arguments, B' continuous by L2 translation, and the jump of U at 0 only affects V''. Hence
    V(t)=t/2+t^3-(4/3)t^2-E(t),
    E(t)=integral_0^t (t-s) U(s-1) ds,
    E(t)=0 for 0<=t<=1,
    E(t)=e^(t-1)-t for 1<=t<=2.                              (2)
V(t)>=0 from its definition. The explicit E(t)>= (t-1)^2/2 for t>=1 through 2 is Lean-checked as a scalar exponential inequality. The integral identities and asymptotic argument are not yet formalized.

## 3. Actual missing-lag profile [written]

Define Q_N(t)=(1/k) sum_{1<=d<tM,d missing from positive differences of A} (t-d/M). For t in a fixed compact subinterval of (0,2), the exact pair count gives
 ||Z_t/alpha-t||^2_[0,R+t]
   = (k*t + 2 sum_{d<tM,d present}(t-d/M))/alpha^2
      -2t^2*k/alpha+t^2(R+t)
   = t/2+t^3-sqrt(2)c*t^2-(2k/alpha^2) Q_N(t)+o(1).         (3)
This uses the triangular sum over all positive integer d<tM, equal to (t^2 M-t)/2+O(1/M), k/alpha and M/alpha^2=N/M, and 2k/alpha^2->1. Uniform rounding errors. For the target, W_t-t=p_t(u)+p_t(R+t-u) on [0,R+t], so its squared norm tends to V(t) uniformly in t on compact intervals by exponential tail estimates.

If c->C, (1) gives integrated e_r^2->0 on compact subintervals of (0,1), and width doubling gives e_t->0 in measure on compact subintervals of (0,2). By the reverse triangle inequality on [0,R+t], (3) then implies Q_N(t)->E(t) in measure (the centered norms are uniformly bounded by (3) and Q_N>=0). Q_N is nondecreasing, and E continuous, so comparison with good widths on either side gives convergence at every fixed t in (0,2). By convexity of Q_N and finite-difference slope bounds, at every fixed 1<t<2 its one-sided slopes converge to E'(t)=e^(t-1)-1. In particular
    #{1<=d<=tM: d missing}/k -> e^(t-1)-1.                    (4)
No uniform global coefficient gap follows yet: general nonmodular sets could satisfy this forced profile. This is an actual lag profile consequence of the equality residual, not a weak endpoint-marginal prediction. The proof has not had independent review.

## 4. Restricted coefficient improvement: sparse-hole modular cuts [written]

Claim for any sequence of integer Sidon sets that are full representatives of modular Sidon sets of period m>=k(k-1)+1: if the number of missing modular positive residues d<= (5/4)M is o(k), then limsup c <= C-10^-6. In particular this applies to full cuts of perfect Singer difference sets (zero modular holes). It applies also to other modular constructions only after checking their short-hole assumption; does not cover arbitrary integer Sidon or subsets of a much larger modular construction with many omitted marks.

Proof by contradiction along a subsequence c->c0 in [C-10^-6,C], possible by Umaru's bound. If the original residues lie in [0,N-1], the excluded circular gap has length >=m-N+1. Since m-N >= k(k-1)+1-N=(2c0+o(1))q^3, it exceeds (5/4)M eventually. Any modular represented d in [1,(5/4)M] must be an actual positive difference: b-a=d+zm and |b-a|<=N-1 force z=0, since d<=m-N. This exact implication and its converse are Lean-checked. Hence Q_N(t)=o(1) uniformly for t in [6/5,5/4]. From (2)-(3), the actual squared centered norm exceeds the profile squared norm by at least E(t)-o(1)>=1/50-o(1) uniformly, since c0<=C. Both squared norms are <=1 for all sufficiently large N: the full expression t/2+t^3-sqrt(2)c0*t^2 is bounded by (5/8)+(5/4)^3-sqrt(2)*0.94*(6/5)^2<1, and V(t) is no larger. Thus the difference of norms is >=1/100-o(1). The reverse triangle inequality gives e_t>=1/100-o(1), and e_t<=2e_(t/2) gives e_r^2>=1/40000-o(1) on [3/5,5/8]. Integrate with weight 4r:
    liminf integral_0^1 4r e_r^2 dr >= (49/800)/40000
                                    = 49/32000000.
But (1) gives limsup <=sqrt(2)*10^-6 <49/32000000, contradiction.
So the asserted restricted gap follows by written reasoning. Scope: not a machine-certified coefficient theorem; exact residual, recurrence identity, L2 transfer and asymptotics still need formalization and specialist review.

## 5. Construction direction: finite gap ranks and affine Singer cuts

For a cyclic Sidon set of k>=2 marks, all k clockwise consecutive gap lengths are distinct positive integers (their ordered modular difference owners are distinct), and their sum is m. If largest is G, distinct integer ranks yield
    2m+k(k-1)<=2kG.
Lean proves the finite distinct-gap sum inequality. Gap uniqueness and cyclic telescoping are written applications. Rotate after a largest gap to put the k marks in [0,m-G], N=m-G+1. For Singer m=k^2-k+1, this gives N<=k^2-(5/2)k+O(1), hence limsup_N (F(N)-sqrt N)>=5/4. This is an elementary refinement of the average-gap argument; no novelty asserted, not unbounded excess.

replay.py independently constructs Singer projective trace-zero sets for 13 small primes and checks all unit dilations, then verifies the winning cut in integers. For p=173, m=30103, k=174, dilation 381, shift 4566, irreducible polynomial X^3+3X^2+1, largest gap 2295, N=27809. Integer difference uniqueness and 174-sqrt(27809)>7.23 checked exactly. These are finite lower-bound witnesses, not records/positive asymptotic coefficient. Current lower-side wall: prove G/k unbounded across a family; conjectural Poisson factorial moment route in Fugsukjit Nov 2026 (aiXiv:2611.00535) is relevant but not proved. The restricted upper result above does not prevent unbounded additive excess, which can be o(N^1/4). Fang's Dec 10 preprint (hexagon:2612.01079v1) distinguishes averaged-law from actual Sidon constraints; no unreviewed theorem imported.

## Certification

TwoFront.lean: local Lean 4.35.0-rc2; six named core declarations report only propext, Classical.choice, Quot.sound. Source contains no proof placeholders; exact-head CI separate. Written claims (2)-(4) and asymptotic modular-cut exclusion are not Lean declarations. No Palomar/FC submission. Next: formalize analytic renewal autocorrelation and exact scaled residual; independently audit restricted theorem, then use actual tail law with same-set owner constraints to attack general coefficient. Construction: exploit dilates, but distinguish finite excess from unbounded excess and fourth-root coefficient.

