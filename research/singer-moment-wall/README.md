# Singer windows: exact integer moment wall and reconstruction

**Verdict:** finite obstruction + exact written equivalence. This is not a
resolution of the unbounded-gap question or Erdős #30, and the histogram
is not claimed to arise from a Singer set. Historical priority for the
finite characterization is not established. This continues PR #66 from
parent d4ff7595c8819384b30361d18e920965b0ed4af9.

## 1. Pin the exact finite problem

Let q >= 2, M=q^2+q+1, and D be a cyclic perfect difference set in Z/MZ
of size q+1: each nonzero oriented difference occurs once. Write a=1_D,
I={0,...,L-1}, 1<=L<=M, and

    X(t) = W_L a(t) = sum_{j=0}^{L-1} a(t+j).

All indices below are cyclic. If C_f(h)=sum_t f(t)f(t+h), then

    C_a(h) = 1+q*1_{h=0},
    sum_t X(t) = (q+1)L,
    C_X(h) = L^2+q*|I intersect (I+h)|.

The last identity follows by expanding the double sum in i,j:
C_X(h) = sum_{i,j in I} C_a(h+j-i). For h=0 this gives the familiar raw
second moment L^2+qL. For 1<=L<M, sliding by one exchanges two distinct
endpoints. Each increment belongs to {-1,0,1}. Exactly q increments are
+1 and exactly q are -1: the two endpoint incidence vectors each have
q+1 ones and overlap once. Equivalently C_X(0)-C_X(1)=q.

## 2. Exact all-scale obstruction (arithmetic Lean module)

Fix any integer C>=2 and t>=1. Put q=1+(C+1)t, L=Cq, m=t(q-C+1).
Construct the histogram with these three positive support values:

    x       multiplicity
    C-1     C(m+1)
    C       (C+1)q+2-2C
    2C      m

Direct polynomial expansion gives the EXACT number of positions,
first moment, and second moment of the genuine Singer window:

    sum n_x = q^2+q+1
    sum x n_x = (q+1)L
    sum x^2 n_x = L^2+qL.

All weights are positive. No atom is zero. Thus neither moment
convergence nor the exact two integer equalities can alone force an
empty window at any fixed C>=2. This is not a non-Sidon set masquerading
as a Singer counterexample: it is a model of the *relaxed numerical
hypotheses*. The pure arithmetic statements, including the explicit
parameterized existential, are in MomentWall.lean.

For arbitrary fixed C, actual prime q are available in the required
progression by Dirichlet's theorem. More strongly one may impose
q=-1 mod C and q=1 mod (C+1) by CRT, giving a coprime residue class
mod C(C+1) and hence unbounded primes satisfying gcd(L,M)=1. This prime
selection is written mathematics, not an extra claim in the Lean module.

## 3. Stronger wall: adjacent sliding constraints do not rescue it

For integer 0<i<C and any polynomial f of degree at most two,

    C(C+1) f(C+i) + C i(C-i) f(C-1)
      = (C+1)(i+1)(C-i) f(C) + i(i+1) f(2C).

This identity is formalized by quadratic_split. For every i=1,...,C-1,
replace the positive numbers of atoms on the right with those on the
left. This fills every integer level C-1,...,2C without changing the
three exact moments. For t>=C^3+1 there is ample budget: total removal
from level C is <=(C+1)C^3, total removal from 2C is <C^3; even after
reserving q extra copies of C-1 and C all level multiplicities are >=2.
Indeed q=(C+1)t+1>=2C, m=t(q-C+1)>=q+2, and the middle weight
minus the removal and q is >= Cq+2-2C-(C+1)C^3 >=2.

Arrange the levels in one ascending run and one descending run
using each intermediate level twice and padding with repeats. This
yields C+1 rises and C+1 falls of unit size. Prefix q-(C+1) alternating
pairs of the two lowest levels, consuming the reserved copies. The
result is a positive cyclic profile with exactly q unit rises and q
unit falls, and identical first/second moments. It matches the exact
lag-1 covariance as well. The window capacity bound is also satisfied:
choose(2C,2)=C(2C-1)<=L-1 for q>=2C.

This *written* stronger statement and the exact checker are not yet a
kernel-checked theorem about lists/cyclic profiles. The splitting
identity is a Lean target. They establish that even the exact adjacent
change count plus the two moments is insufficient as a relaxation.
They do NOT match all higher lags or the complete sliding recurrence
with binary incidence data.

## 4. New exact target: integer full-covariance characterization

**Written theorem.** Assume gcd(L,M)=1, 1<=L<=M. An integer vector X on
Z/MZ is the length-L occupancy vector of some cyclic perfect difference
set of size q+1 if and only if

    sum_t X(t) = (q+1)L
    C_X(h) = L^2 + q |I intersect (I+h)| for every h.

This characterizes some perfect difference set, not membership in a
particular affine Singer orbit. That distinction matters: any cyclic
perfect difference set can provide an integer Sidon cut.

Necessity is section 1. For sufficiency:

1. Solve a_0(t+L)-a_0(t)=X(t+1)-X(t) recursively with a_0(0)=0.
   Coprimality makes stepping by L a single cycle, and the increments
   sum to zero, so this gives an integer vector on the whole circle.
2. W_L a_0 - X has zero adjacent increment, hence equals a constant d.
   Summation gives Md = L(sum a_0 - (q+1)). Coprimality implies L|d.
   Set a(t)=a_0(t)-d/L, giving W_L a=X and sum a=q+1.
3. The integer box operator W_L is injective: if W_L f=0, subtracting
   adjacent equations gives f(t+L)=f(t). Coprimality makes f constant,
   and L>0 makes the constant zero. The reverse box (step -1) is
   injective by the same argument. BoxKernel.lean formalizes this
   argument with the exact explicit orbit-reaching hypotheses, and
   cancellation through the two boxes. The gcd-to-orbit adapter for
   ZMod is not yet formalized here.
4. Expanding correlation gives C_X=W_L W_L^rev C_a. The target right
   side is W_L W_L^rev (1+q*delta_0). Cancel the two injective boxes to
   get C_a(h)=1+q*delta_0(h).
5. At h=0, sum a(t)^2=q+1=sum a(t). Every integer n has n(n-1)>=0,
   with equality only at n=0,1. Thus every a(t) is binary.
   integer_binary_rigidity in MomentWall.lean formalizes this last
   step. The full necessity/reconstruction/correlation composition
   is written, not yet a verified end-to-end Lean theorem.

If some X(t)=0, this produces a cyclic empty interval of length L,
so the cyclic gap has length at least L+1. The usual rotation and
cut give q+1 integer Sidon marks in an interval of length <=M-L.
For L=Cq and unbounded C along suitable parameters, this would
resolve unbounded positive excess (not the full two-sided #30
estimate). This formulation has no independence/Poisson hypothesis.
The **remaining open task** is to construct an integer full-covariance
profile with a zero for unbounded C, or derive an appropriately
strong additional signed moment bound from the exact cyclic geometry.

## 5. Independent replay

Run `python3 research/singer-moment-wall/check_wall.py` and the same
with `python3 -O`. The checker uses exact integer arithmetic, not
probabilistic fits. It verifies:

* 115 exact three-atom histograms, 19 positive cyclic staircase profiles;
* at q=7,L=14: exact 57-position profile with no zeros, correct
  moments and 7 rises/falls, correct lag 1. At lag 2 its covariance
  is 286, but the perfect-difference target is 280. Reconstructing the
  profile yields a nonbinary signed vector, as it must.
* 84 genuine Singer coprime-window roundtrips for primes 2,3,5,7
  using the independent GF(p^3) generator already in PR #66;
* signed integer-vector roundtrip (showing that inversion without
  full covariance does not ensure binary coefficients).

The preceding exact controls passed normally and with optimization.
Both new Lean modules passed locally on leanprover/lean4:v4.35.0-rc2
with `lake env lean -DwarningAsError=true`: exit 0 for MomentWall.lean
(7 declarations), exit 0 for BoxKernel.lean (3 declarations), every
axiom report a subset of propext, Classical.choice, Quot.sound.
The dedicated GitHub workflow verifies the literal PR head separately.
The full cyclic reconstruction in section 4 remains a written theorem. Do not inherit proof status from the base PR; no merge,
Palomar, or FC submission is requested. Earlier prior art: Ruzsa,
*Sidon sets from Erdős and Turán to yesterday*, DOI
10.1112/jlms.70702; Fugsukjit (2026-11), https://aixiv.online/abs/2611.00535
on dilated Singer sets and conditional moment methods; classical
perfect-difference covariance identities. The written characterization
and exact relaxed-model wall are independently derived here, not a
claim of historical priority.
