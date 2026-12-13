# Short inverse and sharp signed energy gate

**Scope**: exact finite lower-side reformulation for Erdős #30, not a
solution of the unbounded-excess question or the full conjecture.
The previous moment wall and box-injectivity theorem are green on
102f136474c9ffd2861bd21bad6b4d231b407228. New proof modules have their
own strict audit; do not inherit certification. No priority claim.

## Exact finite inverse without long recurrence

Take q>=2, C,K positive, C*K=q+1, M=q^2+q+1, L=C*q.
Then K*L=M-1 and gcd(L,M)=1. In Z/MZ define

    W_s^n f(t) = sum_{j=0}^{n-1} f(t+j*s).
    A_X(t) = k - W_L^K X(t+1),  k=q+1.

For arbitrary INTEGER X with sum X=L*k:

    W_1^L W_L^K X(t+1) = W_1^(K*L) X(t+1)
                        = sum X - X(t).

Indeed the first double sum partitions M-1 consecutive indices into
blocks, and the full M-window traverses every residue once. Hence

    W_1^L A_X(t) = X(t).

Conversely for every integer a of sum k, A_(W_1^L a)=a. No positivity
or field hypotheses are necessary for the inverse. Binary incidence
is equivalent to the short dual sums taking precisely the allowed
values k and k-1 (not necessarily both if degenerate parameters).
The Lean targets in ShortInverse.lean include generic box algebra,
both inverse identities with explicit full-cycle mass hypotheses,
and the actual ZMod enumeration/transport.

## Replace all covariance equalities by one integer energy gate

For ANY signed integer vector a on a finite additive group G of order
k^2-k+1, sum a=k>=1, define c(h)=sum_t a(t)a(t+h), E=sum_h c(h)^2.
Then c(0)=sum a^2>=k, sum_h c(h)=k^2, and

    E - (2*k^2-k)
      = (c(0)-k)*(c(0)+k-1)
        + sum_{h != 0} c(h)*(c(h)-1) >= 0.

Each term is nonnegative even with signed a, because n(n-1)>=0 for
all integers n. Equality forces c(0)=k, hence sum a(a-1)=0 and a is
binary. Equality also forces each offzero c to be 0 or 1. Their sum
is k^2-k=|G|-1, so every offzero value is 1. Conversely a binary
perfect difference set of size k has exactly this energy.

The finite signed scalar rigidity and the correlation-mass proof are
the Lean targets in EnergyGate.lean. The written composition is:

* pick q,C,K as above;
* seek an integer cyclic X with X(0)=0, sum X=L*k;
* compute A_X by the explicit short inverse;
* it is enough to establish E(A_X)<=2*k^2-k, a single sharp scalar
  certificate. The mass of A_X is k by summing the inverse and using
  K*L=M-1 (or summing W_1^L A_X=X).
* binary rigidity gives a genuine cyclic perfect difference set, and
  X(0)=0 gives an empty interval. Rotation/cutting yields k integer
  Sidon marks in [1,M-L].

The remaining asymptotic question is attaining the scalar energy
floor with a zero-containing profile for unbounded C. The integer
optimization is exact, not automatically easier than finding a
perfect difference set; it does not assert that such profiles exist.
The full connection to the repository h is written only.

## Independently replayed exact controls

Run python3 and python3 -O research/singer-short-inverse/check_inverse.py.

* 2,128 signed vectors with entries in [-1,2], sum=3, modulus 7:
  exactly 14 attain the scalar floor E=15, all genuine PDS; the
  smallest non-PDS energy observed is 19. This is a finite search,
  not a general energy-gap lower bound.
* 57 genuine and 57 signed mutated short-inverse round trips, over
  all positive divisors C of q+1 for q in [2,3,5,7,11,13,17,19,23,29,31].
* q=199: exhaustively scan unit dilates of one trace-zero Singer
  representative modulo 39801; multiplier 5485 attains gap 2445.
  Choose C=10, L=1990, K=20. A rotated profile has X(0)=0, its short
  inverse is binary with E=79800, and the largest-gap cut verifies
  200 distinct marks in [1,37357] with unique unordered pair sums.
  Consequently h(37357)>=200 and h(37357)-sqrt(37357)>6 because
  194^2=37636>37357. This is a computational witness, no priority or
  record claim; not a kernel-checked instance.
* Both Python modes completed with exit 0, identical outputs.
  The checker uses explicit non-assert guards.

## Prior art / boundaries

The cyclic Singer construction and additive-energy identities are
classical. This is an independently derived exact short-inverse and
signed energy formulation, not a new Singer theorem. The previous
Ruzsa survey and Fugsukjit moment route are cited in the parent PR.
No claim of novelty without exhaustive review, no merge or registry
submission. Every new Lean source is checked under pinned v4.35.0-rc2
with warnings as errors and standard transitive axiom whitelist.
