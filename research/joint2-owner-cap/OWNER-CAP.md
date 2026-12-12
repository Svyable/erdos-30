# Erdős #30 — Joint 2 owner-location cap: clustered argmaxima vs internal lag capacity (Dec 11)

**Verdict: the joint owner-location cap and demand dichotomy are
proved exactly [Lean]; at searched scales they do not flip the
budget [exact-computation] — near-argmax owners are few, but they
share left endpoints (degree up to 21 at `r ≤ 3`) and the proved
cluster cap `(D+H+1)/|C|` sits far above their actual count, so the
dichotomy's clustered/distinct hypotheses are either false or
vacuous there. No uniform ε, no δ, no D-gap, no coefficient, no
demand excess for #30 claimed. ML/OWN = JCO remains the single open
gate; container not dispensed.** Labels: [Lean] [proved-written]
[exact-computation] [input] [open]. This executes
`THRESHOLD.md` §5.1 (joint owner-location cap) from the PR #36
stack; endpoint-anchor per-lag caps were falsified there [input].

## 1. The cap [Lean: `OwnerCap.lean`]

Sidon `A`, endpoint clusters `L, R`, middle `M`, anchors `S`, width
`W`, `spent`, `M_d`, `B = Σ_{d∉spent} M_d`, `J_mid` as in the
PR #36 stack (core restated, not imported).

- **`crossCap`** (internal lag capacity): clusters
  `C ⊆ A ∩ [a, a+D]`, `X ⊆ A ∩ [b, b+H]`, separated `a + D < b`,
  satisfy **`|C|·|X| ≤ D + H + 1`**. Cross-differences `x − c` are
  distinct positive integers in an interval of length `D + H`
  (owner uniqueness). Equality boundary: `A={0,2,3}`, `C={0}`,
  `X={2,3}` gives `2 = D+H+1` [exact-computation].
- **`clustered_owner_cap`**: owners with distinct left endpoints
  clustered in `[b, b+H]` above a separated cluster `C` satisfy
  `|C|·|P| ≤ D + H + 1`. Distinctness is essential (falsifier §3).
- **`matching_owner_cap`**: clustered short owners, distinct left
  and right endpoints, lags `> H`, satisfy **`|P|² ≤ H + W`** —
  the `|P|²` cross-differences `y_q − x_p` are distinct in
  `[1, H+W]`.
- **Far/near argmax split**: `far_r` = owners with location gap
  `M_lag − μ_S(p) ≥ r`; `near_r` = gap `< r` (for `r = 1`, exactly
  owners sitting at an argmax location for their lag).
  **`middleCount_add_mul_far_le_sharpBudget`:
  `J_mid + r·|far_r| ≤ B`.** The owner-map budget
  `ownerBudget = B − r·|far_r|` therefore bounds `J_mid`
  (`middleCount_le_ownerBudget ≤ sharpBudget`), but it depends on
  the owner map through `far_r` — it is not an a priori budget.
  An a priori gain needs `|near_r|` bounded above, which is what
  clustering at argmaxima would have to supply.
- **`joint_demand_dichotomy`**: if near-argmax owners have distinct
  left endpoints clustered in `[b, b+H]` above a separated cluster
  `C ⊆ A ∩ [a, a+D]`, then demand `Dmd ≤ J_mid` and owner count
  `K ≤ |middlePairs|` jointly satisfy
  **`|C|·(Dmd + r·K) ≤ |C|·B + r·(D + H + 1)`**.
  Beating `B` jointly in demand and owner count forces
  near-argmax owners to be unclustered or endpoint-sharing:
  clustered argmaxima are charged against internal lag capacity
  `D + H + 1`, not priced lag-by-lag.

## 2. Exact computation [exact-computation: `owner_cap_check.py`]

Bose–Chowla `p=199, 401`, greedy `m=80`, `W = N^{3/4}`, endpoint
and all-A anchors; `J_mid + r·|far_r| ≤ B` asserted for `r=1..20`,
matching cap asserted on greedy matchings, exhaustive positive
controls on all 463 Sidon subsets of `[0,11]` (far/near budget
`r=0..5` incl. boundaries, `crossCap` all separated cluster pairs,
matching cap all matchings), homometric location-sensitivity
control (`3 ≠ 2`, identical lags). Full grid in `results.txt`.

Owner-map budget gain `B / ownerBudget` and near-argmax structure:

| family | anchors | gain r=1 | gain r=3 | gain best r | near₁ count/distinct/maxdeg | cross-cap bound vs distinct₁ |
|---|---|---|---|---|---|---|
| BC p=199 | endpoint-pt | 1.089 | 1.314 | 3.210 (r=12) | 27 / 8 / 6 | 684 vs 8 |
| BC p=199 | all-A | 1.071 | 1.232 | 1.369 (r=6) | 7 / 5 / 2 | 1957 vs 5 |
| BC p=401 | endpoint-pt | 1.067 | 1.229 | 2.367 (r=14) | 114 / 20 / 18 | 1121 vs 20 |
| BC p=401 | all-A | 1.053 | 1.177 | 1.332 (r=7) | 7 / 4 / 4 | 13957 vs 4 |
| greedy 80 | endpoint-pt | 1.021 | 1.063 | 1.195 (r=15) | 53 / 25 / 8 | not separated |
| greedy 80 | all-A | 1.021 | 1.063 | 1.162 (r=13) | 30 / 26 / 2 | not separated |

The tradeoff is exact and adverse: small `r` keeps near-argmax
owners few and clustered (left range `H ≈ 0.7–0.9·W` at endpoint
anchors) but the far payment `r·|far_r|` gains only `1.02–1.09×`;
large `r` gains up to `3.21×` on the owner-map budget, but then
`near_r` is most owners spread over the whole range
(`H ≈ N`; Bose–Chowla distinct lefts 185–383, max degree 18–30) — the
clustered/distinct hypotheses fail outright, and the gain is
owner-map data, not an a priori cap. At every `r ≤ 3` the proved
cross-cap bound on distinct near lefts exceeds the actual distinct
count by a factor `≥ 56` where separated (endpoint Bose–Chowla) — vacuous — and left-degree
sharing (max degree 6–21) breaks the distinctness hypothesis
directly. Greedy is worse: near lefts are not even separated from
`L` (the argmax cluster is the owner region itself).

## 3. Falsifier controls [exact-computation]

- **Shared endpoints kill the matching cap as stated for all
  owners:** blocks of width `H = W/4` contain 99–167 owners with
  lags `> H`, vs matching cap `√(H+W) = 41–100`; greedy matchings
  (8–10) respect `|P|² ≤ H + W`. Endpoint distinctness in
  `matching_owner_cap` / `clustered_owner_cap` is essential, and
  degree sharing is the actual behaviour at argmaxima.
- **Clustered-argmaxima route killed at searched scales** (not
  Joint 2): no `r` simultaneously gives a non-vacuous proved cap
  on `|near_r|` and a far payment approaching the excess factors
  required from `THRESHOLD.md` (≈1.7–1.9 all-A, ≈10–24 endpoint).
  A profile-realising family saturating the dichotomy would be a
  stronger falsifier; none is claimed [open].

## 4. Residual [open, exact]

1. **Degree-sharing decomposition.** Replace distinctness by a
   proved bound on near-argmax degree at a left endpoint (owners
   `(x, x+d)` with gap `< r`): a cap `Δ_r(x)` summable over the
   argmax region would resurrect the dichotomy with `|near_r|`
   in place of distinct lefts. Data: max degree 6–21 at `r ≤ 3`,
   growing with scale — any such cap must price that growth.
2. **Locgap by distance, not threshold.** `r·|far_r|` wastes the
   actual gap distribution (locgap totals 6.1k–107k vs far
   payments above); a proved deficit growing with distance from
   the argmax region, summed over owner locations via `crossCap`,
   is the quantitative form the threshold split approximates.
3. **Joint-1 demand** at all-A anchors, unchanged [open]. None
   claimed.
4. Container-dispensed check: constraint yes (cap/dichotomy
   defined from `A`, endpoints, owner map; no kernel/cover
   scaffold); proof no (demand excess open; certificate win
   condition `9ab < 8` exact, unchanged [input]).

Stacked on PR #36 (anchored windows + sharper budget + threshold).
No Palomar/upstream/external/new repos. Stack: NT×CO×CA×OC×PR
(spend-once ownership × cross-difference capacity × far/near
argmax split × clustered-argmaxima dichotomy × renewal profile).
