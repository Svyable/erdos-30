# A transverse-lag involution and a signed-smoothing wall

## New route: retain the owners and price short-window escape

Fix a genuine Sidon set and a missing positive difference t. Write u(s) for
the unique starting point of a represented signed nonzero difference s.
If h and h+t both occur, the rectangle with those two edges has transverse
signed differences

    k = u(h) - u(h+t) - t,  k+t = u(h) - u(h+t).

Neither can be zero: a zero transverse difference would make t occur at
the other pair of endpoints. Swapping the two directions in that same
rectangle gives h back. `swap_paired` proves this with only the literal
unique-owner and missing-shift assumptions. `finite_exit_balance` proves
for any selected lag region S that departures equal returns in the finite
paired-lag inventory, not just that individual rows fit.

For a positive longitudinal h, let a=u(h), b=u(h+t), q=a-b and
v=max(0,h-L). The retained weights from the actual cancellation in
[#77](https://github.com/Svyable/erdos-30/pull/77), with anchors allowed to
move, are

    max(0,v-max(0,t-q)) and max(0,v-max(0,q)).

The cutoff hole is b+t, and its reflected counterpart is N-b-h.
Lean checks the scalar formulas, loss at most max(0,min(q,t-q)), the
unconditional lower max(0,min(v,2v-t)), and a summed version after
subtracting missing-lag weights. The price term is zero outside 0<q<t.
The separate #77 proof shows that distinct nested rows have distinct prices
in 1,...,floor((t-1)/2), for total price at most t²/8.

Consequently for query lags h=L+1,...,W, if M misses from the union of
that interval and its translate by t, the two movable-anchor sums have
the written lower bound

    (W-L)(W-L+1)/2 - 2(W-L)M - t²/8.

This gives a macroscopic paired-lag lower bound when the lag inventory is
almost full and t is small. It is NOT the fixed-top-strip lower bound.
Indeed the two anchors sum to N+t-h, and cannot both be in [N-W,N]
when 2W+t-h<N. The concrete Sidon family {0,h+t,Q,Q+h} for t=1 and
Q≫h, with h of order Q^(3/4), retains full raw weight in one orientation
but sends its transverse lag to Q−1. The test rejects bounded escape as
a theorem from Sidonicity alone; it does not reject a theorem that also
assumes the actual near-ceiling profile.

**New flip:** in near-ceiling configurations, quantify the weight of
short-lag rows that switch to a long transverse lag. Either bound that
weight enough to force a short-versus-short contradiction, or price the
corresponding long-to-short returns using jointly observed owner locations.
Neither is supplied by unlocated lag density or the strip estimate.
There is no epsilon or new upper coefficient here.

## Retire a tempting alternate route: signed smoothing with R still nonnegative

In the two-sided Hou–Zhao setup, we may allow individual signed kernels of
mass one as long as the mixed autocorrelation R is nonnegative. The
energy argument needs nonnegativity only after mixing the autocorrelations;
positional covering remains a linear convex combination of the already
required left/right covering inequalities. Padding compact step kernels
does not change this claim. There are genuinely signed examples:
p=(1,−1,2,2)/4 has nonnegative lag autocorrelations (10,1,0,2)/16.

But this relaxation still cannot beat the floor **in Akwei's stated dual
framework**. In the
[pinned manuscript](https://github.com/johnakwei/Science/blob/15609b5ab23a9b5abb4e37684ce5071c7fadb6e5/The_limit_of_vector-valued_smoothing_for_Sidon_sets.pdf),
the proof of Lemma 3.1 completes a square in each boundary correction,
then uses Fubini and the identity for the distribution kernel. All are
bilinear integrations valid for signed densities with compact support;
replace probability language by products of signed densities. Only the
nonnegativity of the multiplier is used in the covering step. Theorem
4.4 then uses R≥0 exactly once, to integrate its pointwise renewal weight
lower bound. Keeping R≥0 therefore leaves b≥4w/3−w²a/2 and ab≥8/9
unchanged. This written scope extension uses Akwei's renewal lemma, not
a new formal proof of it. It does not exclude truly sign-changing R if a
new arithmetic mechanism can pay the negative missing-lag entries.

## Verification

Core arithmetic proof plus Mathlib finite sums: Lean 4.33.1, Mathlib
0df444a360eaa60ab8c11dca51a86af692955474, warnings fatal, 12 audited
declarations, all standard axioms, no admissions. Independent Python
controls are direct sums and signed owners on small genuine Sidon sets,
with scalable transverse escape cases. The asymptotic pricing implication
is a written open research target.
