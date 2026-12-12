# Joint2: ordered-window overlap cuts

**Status: written exact finite theorem, computational controls passed, Lean
candidate pending exact-head CI.** No new coefficient, Joint1/Joint2 resolution,
priority, upstream, or merge claim.

Pinned parent Svyable/erdos-30 #48 at fb43c74d1cfefddf29677d51b4f58c59eaaf690d,
whose corrected definition and six-file 52-axiom audit passed run 48980482343.
Mechanism.lean blob e969614a625e9aeb1be5a28d3a243bf95d363525.
The old #40 definition was vacuous on nontrivial Sidon sets; do not inherit
its status. Import the corrected Mechanism.lean itself.
Lean 4.35.0-rc2; Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55.

## Exact mechanism

For a finite family P of actual ordered pairs (x,y), x<y, and nondecreasing
anchors s_1,...,s_k, let U_i be the pairs whose endpoints lie in [s_i,s_i+W].
If a row is in U_i and U_j (i<j), then it lies in every U_h in between:
its eligible anchor interval is [y-W,x]. Thus U_i intersect the union of all
subsequent U_j equals U_i intersect U_{i+1}. Induction using the two-set
card identity yields

  sum_i |U_i| = |union_i U_i| + sum_i |U_i intersect U_{i+1}|.

No Sidon or distinct-endpoint hypothesis is required for the identity.
Overlaps are actual shorter windows [s_{i+1},s_i+W].
For the corrected parent's P=middlePairs A M W every union row owns a
distinct unspent positive lag, hence

  J_mid <= |[1,W] \ spent| + O,

where O upper bounds the actual adjacent-overlap total. Distinct anchors
give exactly the parent's middleCount on the same anchor set; repeats are
permitted for the list identity, not the set-count transport.

If an anchored demand D exceeds this cut budget by Delta, the parent's
unchanged normalizedShortfall is >= Delta/W. Both O and D are explicit
inputs, not inferred from the near-ceiling profile. This is a different
budget from the sum of independent per-lag maxima. Take the smaller
bound when both are available.

## Hypothesis ledger

- Ordered interval visibility: crossed by convexity and adjacent
  intersection; fails for unsorted anchors.
- Actual pair ownership and unspent lags: crossed via literal parent
  lag_injOn_shortPairs and lag_mem_of_middle with corrected IsSidonDiff,
  L/R subset A and L/M, R/M disjoint. No left/right injectivity.
- Same statistic: distinct-list to Finset and Fubini candidate uses
  actual middleCount, not an alternative normalization.
- Profile-to-overlap cap: owed. The cap is owner/location dependent
  until a priori bounds follow from the actual near-extremal profile.
- Joint1 and uniform normalized demand gap: owed. No epsilon follows
  from finite controls.

## Reproducible controls

Python normal and optimized passed: 463 genuine Sidon subsets of [0,11],
16,668 ordered window cuts (widths 0..11, three anchor families). New
budget strictly tighter in 11,038, old strictly tighter in 22. These are
small finite tests, not a uniform scale estimate. A={0,1,3}, W=3,
anchors (0,1,3), middle {1}: mass 3, overlap 1, new budget 4, old 5.
Sharp raw union control P={(0,1),(0,3),(1,3)} anchors (0,1), W=3:
mass 4 = union 3 + overlap 1. Unsorted (0,10,1) on row (1,2)
gives mass 2, union 1, overlap 0. Duplicate anchors and empty support
are explicit boundaries. Non-Sidon rows (0,1),(10,11),(20,21) each
fit individual width-2 windows but union has 3 rows using the same lag.

## Next flip

Bound adjacent-overlap mass directly from point-count profiles on the
shorter intersection intervals. For actual Sidon A each window pair
count is choose(|A intersect window|,2); for middle pairs subtract
choose(|(A \ M) intersect window|,2). This formula is written here;
the candidate uses actual pair finsets. Seek ordered anchors whose
profile lower demand exceeds unspent lag budget plus an independently
derived upper overlap bound by delta W uniformly. The tested overlap
is not such a bound.

No local Lean executable or network toolchain installation was available.
The exact-head workflow rebuilds the pinned corrected module and the new
module with warnings fatal and 31 named standard-axiom audits, then runs
both Python modes. New proof status is not inherited from the parent.

## Follow-up: occupancy bridge and nonempty controls

The candidate localMiddle_card_eq, window_occupancy, and overlap_occupancy
establish the literal point-count formula. If intersection [t,s+W] has at
most C(s,t) points and at least E(s,t) nonmiddle points, its middle-touching
overlap is <= choose(C(s,t),2)-choose(E(s,t),2). profileBounds requires
these inequalities only on adjacent anchors; profileOverlapBudget sums
them. profile_shortfall composes the cap with the unchanged normalized
defect. Thus the remaining analytic input is now expressed exclusively in
point counts and uniform demand, not unknown pair assignments.

The original 16,668 small cases include empty middle inventories. They are
not evidence of typical asymptotic tightness. An independent larger-scale
profile.py check constructs genuine Bose-Chowla Sidon sets using a finite
field of order p^2, for p=11,23,47,101. Both normal and optimized runs:
48 cuts, 45 nonempty, new tighter 44, old tighter 0; at p=101,W=1012 with
15 endpoint anchors J_mid=557, adjacent overlap=402, old budget=7362,
new budget=1359. Widths selected using floating powers only to choose the
integer test widths; all identities and comparisons use exact integers.
These are diagnostics with actual overlaps, not uniform profile upper
bounds. No fresh Lean build receipt exists yet.
