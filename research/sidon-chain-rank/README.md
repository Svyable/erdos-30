# Sidon #30: difference-only suppression chains and polynomial band obstruction

**Status: unconditional finite Lean theorems; no full #30 solution, no improved asymptotic exponent or literature-priority claim.** Stacked on #82. The earlier cyclic-gap proof remains partially written.

## Upper: remove the pairwise-sum assumption

Let A be a strong integer Sidon set, E a subset of reserved endpoint marks,
and M=A\E. A list of r internal owners (u_i,v_i) has u_i>v_i, both
marks in M, and positive lag d_i=u_i-v_i. Assume only that
d_i-d_j is a nonzero difference of E for every i<j.
No assumption on d_i+d_j is made.

If two upper marks coincide, the difference of the two lower marks
equals a reserved difference. Since positive and negative nonzero
differences have unique ordered owners, both lower marks would be in E,
contradiction. The same argument applies to coinciding lower marks.
Thus the two lists U and V of upper and lower marks have no repetitions.

They need not be mutually disjoint. Put U0=U\V and V0=V\U, and c=|U0|.
Then |U0|=|V0|=c and sum_i d_i=sum U0-sum V0 by exact cancellation.
The union V ∪ U0 consumes r+c distinct middle marks.
If M is in [lo,hi], integer rank packing gives

    r+c <= |M|,
    sum_i d_i+c(c-1) <= c(hi-lo),
    sum_i d_i+r(r-1) <= r(hi-lo).

These are three complete finite Lean theorems: chain_mark_capacity,
chain_span_cost, difference_only_span_cost. The equality of endpoint
counts and the telescoping weight identity are also Lean-checked.

Sharp example: A={0,2,20,23,28}, E={0,2}. Lags 3 and 5 have
difference -2 reserved and sum 8 not reserved. Their owners form the
chain 20 -> 23 -> 28. Here r=2,c=1, |M|=3, span=8 and both first
inequalities are exact equalities. Lean verifies the genuine Sidon
predicate, the one-mask hypothesis, the endpoint counts and the
failure of the sum mask.

The open upper target is to obtain a large enough difference-only
masked family from a near-extremal profile and account for cross owners.
No such existence or profile implication is assumed proved.

## Lower: replace the four-bin step by a polynomial moment obstruction

For a finite list x of 16 arbitrary integer points, with repetitions
allowed, put P_2=sum_{a<b}(x_a-x_b)^2 and P_4=sum_{a<b}(x_a-x_b)^4.

**Lean theorem:** P_2(x)^2 <= 64 P_4(x).

For an arbitrary integer list of n points, let m_j=sum_i x_i^j.
The code proves the exact identities

    P_2 = n*m_2-m_1^2,
    P_4 = n*m_4-4*m_1*m_3+3*m_2^2.

When m_1=0, Cauchy gives n*m_4 >= m_2^2 and hence
n^2*P_4 >= 4*P_2^2. For n=16, integral centering y_i=16*x_i-m_1
preserves the inequality after the exact scaling factors 256 and
65536 are canceled. The constant 64 is sharp: eight zeroes and
eight ones achieve equality, checked in Lean.

The theorem ensemble_moment_obstruction proves, for any finite list
of 16-point configurations (no independence required),

    (sum P_2)^2 <= 64*(sample count)*(sum P_4).

The robust theorem uniform_band_moments_impossible excludes, for any
positive k and nonempty sample list, simultaneous bounds

    mean P_2 >= (99/10)*k^2,
    mean P_4 <= (151/100)*k^4.

The contradiction is the exact scalar comparison 9801>9664.

### Finite rank transfer: no convergence hypothesis

For distinct nonnegative integers X, fix an integer cutoff m.
Let g=# {x>=m}, b=# {x<m}; write R_f(m,n)=sum_{i=0}^{n-1} f(m+i).
For any integer test f with 0<=f<=H and
|f(a)-f(b)|<=L|a-b| (L>=0), Lean proves

    |sum_X f - R_f(m,|X|)|
      <= L*(sum_X x - R_id(m,g)) + b*H,
    R_id(m,g)=g*m+g(g-1)/2.

Proof: sort the good integers increasingly; their j-th value is at
least m+j (zero-based). Their excess sum is precisely the rank slack.
The Lipschitz inequality charges each displacement. Compare the bad
values with the remaining b ideal ranks using 0<=f<=H. Since the bad
values are nonnegative, the actual total sum bounds the good sum.

Also, if X is bounded above by G and n=|X|, Lean proves

    b*(G-m+1-n)+b(b+1)/2
      <= n*G-n(n-1)/2-sum_X x.

This is the exact low-outlier cost, with the additional quadratic term
retained. Finally isolate_band subtracts two prefix tests with the SAME
test function, adding their errors, not inventing independence.

### How this attacks actual cyclic perfect difference sets (written bridge)

For k marks in the cyclic group of order k^2-k+1, the clockwise gaps
are distinct and their sum is the group order. Let S_r(i) be the sum of
r successive cyclic gaps. For fixed r<k the first r bands together
contain rk distinct positive integers and their sum is
r(r+1)(k^2-k+1)/2.

Suppose along k->infinity that the largest gap G/k tends to 3/2.
The upper-rank inequality and the low-outlier penalty imply that for
each fixed eta>0 the fraction of gaps below (1/2-eta)k tends to zero.
For each fixed r<=15 the number of block sums containing any such
gap is at most r(r+1)/2 times the number of bad gaps. The other block
sums are above (1/2-eta)k. Their normalized rank slack, using the
actual total above and then taking eta->0, tends to zero. The new
finite rank-transfer and prefix subtraction lemmas are the exact
integer mechanisms behind convergence of the r-th band normalized
by k to the uniform measure on [r-1/2,r+1/2]. For the polynomial
tests, all r<=15 block sums are bounded by 24k eventually; one may
clip outside that domain and use a bounded Lipschitz test. The
cyclic enumeration and the scaled limiting/quantitative estimates
as applied to that domain are not yet Lean-formalized.

Now take the k configurations consisting of the sixteen centered
prefix sums X_j(i)=S_j(i)-j*k, j=0,...,15. For each j<ell, as i
runs through the cycle their difference divided by k is distributed
as S_(ell-j)/k-(ell-j), up to an immaterial sign. The uniform
[-1/2,1/2] moments are 1/12 and 1/80. There are 120 pairs, so
the average P_2/k^2 would converge to 10 and the average P_4/k^4
would converge to 3/2. These eventually contradict the certified
finite robust moment theorem.

Thus this gives an alternate written qualitative proof of a uniform
positive gap above the elementary 3/2 cyclic-gap coefficient.
The earlier #82 written quantitative result is not upgraded to an
end-to-end Lean theorem here, and no better numerical gap or
unbounded positive excess is claimed. A fixed improvement of this
kind cannot by itself disprove the subpolynomial error conjecture.

## Exact wall and validation

Upper: derive the actual mask and middle/cross allocation at the
near-ceiling scale. Lower: formalize cyclic block enumeration and
scaled moment transfer; then try varying the number of bands.
The moment obstruction avoids a periodic bin-origin integration,
so this is a distinct proof mechanism, not a claimed new bound.

Relevant prior art: Ruzsa, Sidon sets from Erdős and Turán to yesterday,
doi:10.1112/jlms.70702 (unbounded additive excess still open);
Carter–O'Bryant–Tao, arXiv:2610.36207 (diameter estimates).

The new finite declarations use the existing core Lean file and
standard axioms only. Strict local replay and normal/optimized
Python checks are required; the dedicated workflow also checks
the exact head.

Local pinned Lean 4.35.0-rc2 warning-as-error replay exit 0.
27 new and 80 total named transport declarations audited:
only standard axioms or no axioms. Both Python replay modes pass
2956 genuine normalized rulers, 7356 difference-masked families
(5316 with shared vertices), 40704 weighted rank tests, 4500
sixteen-point moment samples, and 729 smaller lists. The explicit
sharp chain and moment controls also pass. No external CI success
is claimed before checking the committed head.
