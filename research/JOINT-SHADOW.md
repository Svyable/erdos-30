# Joint shadow transport, nonvacuity, and the boxcar obstruction

Base: PR #20, 0198501c1cd97f50f921c0ee1aa77d66ab0779a2. This branch remains an internal draft. It proves no uniform defect gap and improves no asymptotic coefficient.

## The corrected hypothesis

The previous `IsSidonDiff` compared the zero differences a−a and b−b and therefore forced every two members to be equal. A green audit of that predicate could not certify an ordinary Sidon theorem. The file retains it as `LegacySidonDiff`, proves `legacy_subsingleton`, and replaces it with uniqueness of nonzero ordered differences. Theorems `sidon_diff_iff_sum` and `sidon_diff_iff_isSidon` identify the replacement with uniqueness of unordered sums (including doubles) and with this repository's exact vendored formal-conjectures `IsSidon` API, including its quantifier order.

The wrap demand cardinality and present/missing dichotomy are re-established under this same corrected hypothesis. The older WrapOwnership PR #17 used the degenerate predicate too; its old audit is not transferred. The new `card_wrapSet` and `wrap_dichotomy` count demand and owners on the same A.

## What the shadow transport proves

For an interior owner l<x<y<r of a wrap y−x=N+l−r, the actual differences y−l and r−x lie strictly between the short and long differences, are distinct, sum to N, and satisfy l+x+N=r+y. Across one fixed left cut l≤cut<x, a shadow identifies the entire configuration: same-orientation equality determines one endpoint pair, then complementarity determines the other; opposite-orientation equality contradicts the cut. Thus distinct configurations consume disjoint pairs of complementary shadow differences on A.

This transport has no quantitative implication for the boxcar moment without an additional hypothesis. It does not handle one-interior-endpoint owners or internal cluster owners, and it supplies no uniform profile estimate.

## A uniform counterfamily to local shadow pricing

For every integer H≥2 and N≥3H+3, put

A={0,H,H+1,N−1}, l=0, x=H, y=H+1, r=N−1.

This is Sidon. Its six positive differences, in increasing order, are

1 < H < H+1 < N−H−2 < N−H−1 < N−1.

The short gap y−x=1 is exactly the wrap N+l−r, yet both forced shadows are beyond the boxcar window:

y−l=H+1>H, and r−x=N−H−1>H.

For the unnormalised nonnegative boxcar weight w_H(d)=max(H−d,0), their total weight is zero while w_H(1)=H−1>0. Theorems `interior_shadow_escape` and `shadow_escape_zero_weight` assert this for all such H,N; no finite grid search is used.

This kills a positive local shadow-payment bound derived solely from Sidon, the wrap equation, and interior order. It does **not** kill the target profile-class gap: these sets have only four points and are not near-extremal. The missing bridge must use a quantitative lower bound on the relevant mass or a nonlocal profile cost, on the same near-extremal family.

## Controls and evidence boundary

`two_point_control` separates the corrected and legacy predicates on {0,1}. `four_point_shadow_control` verifies A={0,1,4,10}, N=13, short=3, long=10, shadows=4,9; the perturbation {0,1,4,8} is rejected because 0+8=4+4.

The workflow checks out the exact PR head, compiles OwnerTransversal with warnings as errors, requires the named declaration audit lines, and permits only propext, Classical.choice, and Quot.sound. Successful older heads cannot certify later edits; use the current run and SHA. No native_decide, sorry, or unproved analytic premise is used in the new finite declarations.
