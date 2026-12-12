# Erdős #30 — Joint 2 anchored-window joint count (Dec 11)

**Verdict: no uniform ε, no δ, no coefficient, no demand excess for
#30 claimed. ML/OWN = JCO remains the single open gate; container not
dispensed.** Labels: [Lean] [proved-written] [exact-computation]
[input] [open]. Inputs: PR #28 (two-joint spec, Joint 1/2 open),
PR #30 (spend-once middle budget, shortfall dichotomy, demands open),
and Sven's Dec 11 relaxation counterexample [input, written + replay]:
at the endpoint-budget threshold a formal middle can fill every
unspent short lag and pass every translation-invariant quadratic test
of those lag counts (exact threshold proved, 640 cases replayed).
That kills the lag-count relaxation, not Joint 2: the formal middle
drops where pairs occur and which points they share. This note pins
the replacement test Sven directed: joint counts in windows anchored
to the endpoints.

## 1. The statistic [Lean: `AnchoredWindow.lean`]

Sidon `A`, endpoint clusters `L, R`, width `W`, anchor set determined
by the endpoints, `S = anchorsOf L R W = L ∪ {r − W : r ∈ R}` (left
points anchor windows to the right; right points anchor windows
ending at them):

```
J(A, S, W) = Σ_{s ∈ S} C(|A ∩ [s, s+W]|, 2).
```

- `anchoredCount_le`: `J ≤ |S| · W`. Each anchored window has
  diameter `W`; its internal pairs spend distinct lags in `[1, W]`,
  exact capacity `C(n, 2) ≤ W` (`window_choose_le`).
- `anchoredCount_eq_sum_pairs`: `J = Σ_{short pairs {x,y}} μ_S(x, y)`
  with anchor multiplicity `μ_S(x, y) = #{s ∈ S : s ≤ x, y ≤ s + W}`.
  `μ` depends on the pair's location `x`, not only its lag `y − x`.
  Sliding `S` over all translates makes `μ` a function of the lag
  alone — that is precisely the translation-invariant case the
  formal middle passes. Anchoring breaks it.

## 2. Lag counts cannot see `J` [Lean + exact-computation]

`lagMultiset_not_determine_anchoredCount`: no function of the lag
multiset computes `J(·, {0, 13}, 4)`. Witness (homometric Sidon
pair): `{0,1,4,10,12,17}` and `{0,1,8,11,13,17}` have identical lag
multisets (lags `1..13, 16, 17`, each once) but anchored counts
`3 ≠ 2` at endpoint anchors `S = {0, 17−4}`. Every
translation-invariant test of lag counts, quadratic or not, factors
through the lag multiset, hence is blind to `J`. Sliding-window
counts of the pair agree for every `W` [exact-computation,
`anchored_check.py`]. This is the finite mechanism under Sven's
threshold counterexample: location/shared points are exactly the
dropped data, and anchoring is exactly where they re-enter.

## 3. Finite anchored dichotomy [Lean, conditional]

`exists_window_lt_of_demand_gt`: if profile demands `m s` on
anchored-window occupancy satisfy `Σ_{s ∈ S} C(m s, 2) > |S| · W`,
some anchored window has occupancy `< m s`. Same shape as PR #30
`shortfall_ge_excess`, with anchored occupancy shortfall feeding `P`
(profile deviation) instead of lag shortfall feeding `d`. Conditional
on demands; no excess claimed.

## 4. Exact computation: naive budget is loose [exact-computation]

`anchored_check.py` (+ `results.txt`), Sidon asserted exactly,
identity and budget asserted on every row. Endpoint windows width
`X ≈ N^{3/4}/2`, anchors `S = L ∪ {r − W : r ∈ R}`:

| family | W | \|S\| | J | J/(\|S\|·W) |
|---|---|---|---|---|
| Bose–Chowla p=101 | √N=101 | 16 | 28 | 0.017 |
| Bose–Chowla p=101 | N^{3/4}=1008 | 16 | 1045 | 0.065 |
| Bose–Chowla p=199 | √N=198 | 18 | 65 | 0.018 |
| Bose–Chowla p=199 | N^{3/4}=2793 | 18 | 1699 | 0.034 |
| greedy m=80 | √N=125 | 25 | 366 | 0.117 |
| greedy m=80 | N^{3/4}=1402 | 25 | 5309 | 0.152 |

Reading: at standard scales anchored windows are far from lag
capacity (`C(n,2) ≪ W`), so `|S| · W` is not the binding budget and
§3 cannot fire with profile-realistic demands at these anchors/widths.
Evidence only; no rate claimed. The binding constraint, if any, must
come from a sharper anchored budget (e.g. lag-capacity weighted by
maximal multiplicity per lag, with endpoint-spent lags excluded as in
PR #30) or from anchor/width choices where occupancy is forced high
relative to `W`. That choice is the search; tuning
translation-invariant filters is dead [input].

## 5. Test protocol / residual [open, exact]

1. **Sharper anchored budget.** Prove `J_mid ≤ Σ_{d ≤ W, d ∉ spent}
   M_d`, `M_d = max_x μ_S(x, x+d)`, for the middle-touching part of
   `J` (endpoint-spent lags excluded by owner uniqueness, PR #30).
   Compare against occupancy demand from the Joint-1 profile in
   anchored windows. Excess `≥ δ · (scale)` with fixed `δ > 0`
   would feed §3 / PR #28 compression; none claimed.
2. **Anchor/width search.** Endpoint-point anchors vs dense endpoint
   region anchors; `W` between `√N` and `N^{3/4}`; falsifier: a
   near-extremal family (or formal profile-realizing family) whose
   anchored demand stays under every such budget at all scales kills
   this route, not Joint 2.
3. Container-dispensed check: constraint yes (`J`, `μ`, demands
   defined from `A` and endpoints, no kernel/cover scaffold); proof
   no (budget sharpening and demand excess both open; certificate
   win condition `9ab < 8` exact, unchanged [input]).

Draft only. No Palomar/upstream/external/new repos. Stacked on
PR #35 (two-joint + middle-budget landing). Stack:
NT×CO×CA×OC×PR (11B75/11N37 × spend-once budget × anchored-window
occupancy × adversarial demand excess × renewal profile).
