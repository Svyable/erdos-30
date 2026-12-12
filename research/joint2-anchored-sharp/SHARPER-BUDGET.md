# Erdős #30 — Joint 2 sharper anchored budget (Dec 11)

**Verdict: the multiplicity-weighted budget is proved exactly
[Lean]; no uniform ε, no δ, no D-gap, no coefficient, no demand
excess for #30 claimed. ML/OWN = JCO remains the single open gate;
container not dispensed.** Labels: [Lean] [proved-written]
[exact-computation] [input] [open]. This closes PR #36 residual
§5.1 as a *budget* and runs its §5.2 anchor/width search; the search
outcome is a quantified tradeoff, not an excess: tightness and
location sensitivity pull in opposite directions (below).

## 1. The sharper budget [Lean: `SharperBudget.lean`]

Sidon `A`, endpoint clusters `L, R ⊆ A`, middle `M` disjoint from
both, anchors `S`, width `W`, `spent = (Δ⁺(L) ∪ Δ⁺(R)) ∩ [1,W]`,
`M_d = max_x μ_S(x, x+d)` (defined as
`max_{s∈S} #{t∈S : s ≤ t ≤ s+W−d}`, equal by sliding the interval
to an anchor; `anchorMultiplicity_le_maxMult`):

- `middleCount_le_sharpBudget`:
  **`J_mid ≤ Σ_{d∈[1,W]\spent} M_d =: B`.**
  Mechanism: owner uniqueness only. Each middle-touching short pair
  owns a distinct lag, that lag is unspent (an endpoint-internal
  owner would be the same pair, contradicting disjointness), and
  its multiplicity is `≤ M_d` at its lag.
- `pairCount_le_fullBudget`: `J ≤ Σ_{d∈[1,W]} M_d` (pair form of
  `J`, PR #36 identity).
- `sharpBudget_le`: `B ≤ (W − |spent|)·|S|`, beating PR #36's naive
  `|S|·W`; in the search `B/(|S|W)` is typically `0.03–0.6`.
- `sharpBudget_eq_middleCount_add_slack`: **exact slack split**
  `B = J_mid + unseen + locgap`, where `unseen` sums `M_d` over
  unspent lags no middle-touching pair owns and `locgap` sums
  `M_{lag} − μ_S(pair)` over middle-touching pairs. Every unit of
  looseness is attributed; nothing is hidden in an inequality.
- `shortfall_ge_excess` (conditional dichotomy): demand `D` on
  `J_mid` fails by `≥ D − B`. Supplying `D > B` from Joint 1 is the
  open content; none is supplied here.
- `cluster_le_maxMult`: an anchor cluster of diameter `≤ W−d`
  forces `M_d ≥` cluster size. Endpoint anchors therefore cannot
  make `M_d` small at short lags: `M_d ≥ max(|L|,|R|)` for
  `d ≤ W − diam` [proved-written from the lemma]. This is the
  structural reason endpoint-anchor budgets stay loose.
- `maxMult_antitone`, `maxMult_le_card`: `M_d` antitone in `d`,
  `≤ |S|`.

## 2. Anchor/width search [exact-computation: `sharp_check.py`]

75 rows: Bose–Chowla `p=101,199` and greedy `m=80` at
`W ≈ N^α`, `α ∈ {0.5, 0.625, 0.75, 0.875}`, Bose–Chowla `p=401`
at `α=0.75`; anchors endpoint-pt (`L ∪ {r−W}`), left-only, all-A,
middle-pt, endpoint+middle, uniform grid (step `≈√N`). Endpoint
windows width `X ≈ N^{3/4}/2` as in PR #30/#36. Sidon, the
`J` identity, `J_mid ≤ B`, `J ≤ B_full`, the slack split, and
`M_d` against brute force are asserted exactly on every row.

Bose–Chowla `p=199`, `α=0.75`, `W=2793` (full grid in
`results.txt`):

| anchors | \|S\| | J_mid | B | J_mid/B | B/(\|S\|W) | locgap/B |
|---|---|---|---|---|---|---|
| endpoint-pt | 18 | 1315 | 31320 | 0.042 | 0.623 | 0.914 |
| left-only | 5 | 313 | 10593 | 0.030 | 0.759 | 0.928 |
| endpoint+middle | 199 | 20849 | 57126 | 0.365 | 0.103 | 0.593 |
| all-A | 199 | 19847 | 38883 | 0.510 | 0.070 | 0.448 |
| middle-pt | 181 | 19534 | 37051 | 0.527 | 0.073 | 0.433 |
| grid | 199 | 17844 | 19969 | 0.894 | 0.036 | 0.069 |

Endpoint-pt at `α=0.75` across scale: `J_mid/B = 0.100, 0.042,
0.065` for `p=101, 199, 401` — no monotone trend claimed, but it
stays `≤ 0.10`, and `≥ 90%` of the slack is location gap, not
unseen lags (Bose–Chowla owns almost every lag; the owner is just
rarely near an endpoint anchor, while `M_d` prices the best
location). Greedy is the opposite: unseen lags dominate
(`unseen/B ≈ 0.55` at `α=0.75`), as expected for a non-saturating
family.

## 3. The tradeoff [proved-written + exact-computation]

- **Grid anchors are tight but nearly blind.** For a uniform grid,
  `μ_S(x, x+d)` varies by `≤ 1` in `x` (asserted exactly in the
  script; interval of length `W−d` over a lattice). So `J_mid` at
  grid anchors is, up to `O(#pairs)`, a function of the lag
  multiset — exactly the translation-invariant data Sven's formal
  middle passes [input, PR #36]. Its `0.894` tightness therefore
  cannot be spent against the formal middle: a demand `D > B`
  there would already contradict lag data alone.
- **Endpoint anchors see location but pay for the best location.**
  `M_d` is a max over `x`; the owner of lag `d` is usually
  elsewhere, and `cluster_le_maxMult` floors `M_d` at the endpoint
  cluster size. Demand would have to beat actual `J_mid` by a
  factor `B/J_mid ≈ 10–24` at `α=0.75` endpoint anchors on
  Bose–Chowla to fire the dichotomy. No Joint-1 demand of that
  size is known or claimed.
- Middle/all-A anchors sit between: ratio `≈ 0.51–0.57` at
  `α=0.75`, location-sensitive (anchors are the points themselves),
  required excess factor `≈ 1.8–2.0` over actual `J_mid`.

Reading: sharpening `|S|W → Σ M_d` is real (factor `2–28` in the
grid) but does not by itself create a demand excess at any
searched anchor/width. The max-over-location in `M_d` is the
remaining looseness, and it is exactly the location information
the formal middle drops — the budget prices the best location for
every lag simultaneously, which no single Sidon set realizes.

## 4. Residual [open, exact]

1. **Location-restricted multiplicity.** Replace `M_d` by a cap
   that knows where lag `d`'s owner can sit given the endpoint
   profile (e.g. owner-location weights, or `M_d` restricted to
   `x` in profile-allowed regions with the complementary region
   charged to `P`). Any such cap must still be a theorem for every
   Sidon `A`, not a fit to Bose–Chowla. Falsifier: a
   profile-realizing family whose `J_mid` stays under every such
   budget at all scales kills this route, not Joint 2.
2. **Weighted anchors.** Weights `w_s ≥ 0`, budget
   `Σ_{d∉spent} max_x Σ_{s∈[x+d−W,x]} w_s` vs weighted demand;
   optimize `w` adversarially (constraint loop [input]) to maximize
   tightness at fixed location sensitivity. The grid/endpoint
   rows above are the two ends of that frontier in the searched
   grid; whether the frontier has a useful middle is open.
3. **Joint-1 demand.** Unchanged: demands with excess `≥ δ·scale`,
   fixed `δ > 0`, from the forced profile. None claimed.
4. Container-dispensed check: constraint yes (`J_mid`, `M_d`,
   `spent`, slack split defined from `A` and endpoints, no
   kernel/cover scaffold); proof no (demand excess open;
   certificate win condition `9ab < 8` exact, unchanged [input]).

Stacked on PR #36 (anchored windows). No Palomar/upstream/external/
new repos. Stack: NT×CO×CA×OC×PR (spend-once lag ownership ×
multiplicity-weighted budget × exact slack attribution ×
adversarial demand excess × renewal profile).
