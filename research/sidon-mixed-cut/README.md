# Joint2 mixed sum/lag cut

Pinned parent PR #48, fb43c74d1cfefddf29677d51b4f58c59eaaf690d, Mechanism.lean blob e969614a625e9aeb1be5a28d3a243bf95d363525. Uses its repaired nonzero difference convention and exact middleCount, not the historical vacuous owner-cap formulation.

## Written theorem (Lean candidate until dedicated exact-head CI)

Let D=[1,W] minus endpoint-spent lags. Given U⊆D, charge the pairs with lag outside U by the original per-lag maximum M_d. Charge those with lag in U by their unique sum slots, using the sum-neighborhood V(U) of possible sums in the actual enclosing box after diagonal exclusion. A compatible d,s must have integral endpoints, remain in the box, and touch M (at least one of (s-d)/2,(s+d)/2 belongs to M). If r≤d for all d∈U, each such pair contributes at most

  C_r(s) = #{t∈S : 2t+r≤s, s+r≤2(t+W)}.

Thus on the actual corrected Sidon set

  J_mid ≤ Σ_(d∈D\U) M_d + Σ_(s∈V(U)) C_r(s).

Both injections are on the same actual pair family; shared endpoints do not hurt. No independence of anchors or geometry is assumed. U=empty recovers sharpBudget exactly. One can minimize over cuts without claiming the minimum is attained by the chosen threshold cuts or that it improves asymptotics. V is a relaxation: it does not require the other reconstructed endpoint to belong to A. The point is to retain location without enumerating the actual pair graph.

## Ledger
Crossed: actual corrected Sidon uniqueness of lag; actual sum uniqueness via difference identity; diagonal exclusion; membership in unspent lag inventory from #48; anchored-window sum cap from exact coordinate algebra. Inputs retained: L,R⊆A, L∩M=R∩M=empty, box contains A, lag cut lower threshold r. Not crossed: Joint1 profile demand, uniform gain over best cut, near-extremal coefficient improvement. Not imported from #52; related parity/diagonal result credited. Classical cut-cover counting is a donor, not a priority claim.

## Checks
Independent direct integer JS execution: {"sets":216,"cases":38184,"gains":19118,"strict":15412,"witness":{"J":2,"old":3,"B":2},"boundary":{"J":0,"old":0,"B":0}}. Actual A={0,1,3}, L={0}, R={3}, M={1}, W=3, S={0}: original budget 3, mixed budget 2, actual count 2, U={2,3}. Three-term progression negative control, empty cut and empty-anchor boundary. Finite gains are not a profile theorem.

New source has nine named audit targets and dedicated CI. Local Lean unavailable in this session. Candidate status until the actual kernel job succeeds. No external submission or merge.
