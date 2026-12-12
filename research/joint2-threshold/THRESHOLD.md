# Erdős #30 — Joint 2 budget threshold (Dec 11)

**Verdict: the two sanctioned sharpenings of the sharper budget —
location-restricted (strip) multiplicity and weighted anchors — are
proved exactly [Lean] and do not flip the budget at searched scales
[exact-computation]; endpoint anchors are provably threshold-blocked
by a cluster floor [Lean]. No uniform ε, no δ, no D-gap, no
coefficient, no demand excess for #30 claimed. ML/OWN = JCO remains
the single open gate; container not dispensed.** Labels: [Lean]
[proved-written] [exact-computation] [input] [open]. This executes
`SHARPER-BUDGET.md` §4.1–4.2 and prices §4.3.

## 1. Master cap lemma [Lean: `ThresholdBudget.lean`]

`middleSum_le_capBudget`: for any pair statistic `f` and per-lag cap
`cap` with `f p ≤ cap (lag p)` on middle-touching short pairs,
`Σ f ≤ Σ_{d∈[1,W]\spent} cap d`. Every budget of this shape factors
through owner uniqueness + a per-pair cap; sharpening = exhibiting a
cap that sums below `Σ M_d` against profile demand. Instances:

- **Strip cap** (§4.1): `stripMaxMult S W lo hi d = max_{x∈[lo,hi]}
  μ_S(x,x+d)`; `middleCount_le_stripBudget` (owner left endpoints in
  the strip), `stripBudget_le_sharpBudget`, and the strip floor
  `cluster_le_stripMaxMult`: a cluster fitting in some strip
  location's anchor interval forces the strip cap `≥ |C|`.
- **Weighted cap** (§4.2): `weightedMaxMult` for arbitrary
  `w : ℤ → ℕ`; `weightedMultiplicity_le_weightedMaxMult` (sliding to
  least anchor), `weightedMiddleCount_le_weightedBudget` for every
  `w`. Location sensitivity retained: homometric witness weighted
  counts `6 ≠ 3` at identical lag multisets [exact-computation].

## 2. Two exact constraints on any per-lag cap [Lean]

- **Occupancy cap** `choose_maxMult_le`: if `S ⊆ A` (all-A / middle
  anchors), `C(M_d,2) ≤ W−d` for every lag, summed in
  `sum_choose_maxMult_le`. The cap is itself Sidon-limited; summed,
  `Σ√(2(W−d)) ≈ (2√2/3)W^{3/2}` — the framework floor reappears as
  the ceiling on what this budget shape can ever charge. A demand
  beating `B` at all-A anchors must beat this cap sum.
- **Cluster floor** `clusterFloor_le_sharpBudget`: anchor cluster
  `C`, diameter `≤ D` ⟹ `B ≥ |C|·#{d ≤ W−D, d ∉ spent}`.
  `not_demand_gt_sharpBudget_of_le_clusterFloor` and its
  occupancy-demand form: demand at or below the floor provably
  cannot fire the shortfall dichotomy. At endpoint anchors `C` is an
  endpoint cluster itself — the budget must price its own location.

## 3. Exact computation [exact-computation: `threshold_check.py`]

Bose–Chowla `p=199, 401`, greedy `m=80`, `W = N^{3/4}`, endpoint
windows `X = N^{3/4}/2`; all assertions exact (Sidon, strip chain
`J_mid ≤ B_strip ≤ B`, weighted `J_w ≤ B_w` with integer weights,
floor `≤ B`, occupancy cap every lag). Full grid in `results.txt`.

Strip (owner strip `[X−W, N−X]`):

| family | anchors | J_mid/B | J_mid/B_strip |
|---|---|---|---|
| BC p=199 | endpoint-pt | 0.042 | 0.042 (B_strip = B) |
| BC p=199 | all-A | 0.510 | 0.536 |
| BC p=401 | endpoint-pt | 0.065 | 0.065 (B_strip = B) |
| BC p=401 | all-A | 0.538 | 0.578 |
| greedy 80 | endpoint-pt | 0.151 | 0.151 (B_strip = B) |
| greedy 80 | all-A | 0.189 | 0.189 |

Weighted all-A, `w_β(a) ∝ ((min(a,N−a)+X)/N)^{−β}`, ratio `J_w/B_w`:
endpoint-heavy `β>0` strictly worse on every family (BC p=401:
`β=0.25 → 0.357`, `β=0.5 → 0.241`, `β=1 → 0.117` vs uniform
`0.538`); middle-heavy `β<0` at best marginal (BC p=401
`β=−0.25 → 0.559`, greedy `β=−0.5 → 0.227` vs `0.189`; BC p=199
uniform is optimal in the family). No searched weight approaches
the excess factor `≈1.7–1.9` over actual `J_mid` that firing needs.

Cluster floor at endpoint anchors (larger endpoint cluster):
`floor/B = 0.787` (BC p=199), `0.620` (BC p=401), `0.514` (greedy).
Threshold occupancy `m*` (least `m` with `|S|·C(m,2) > floor`) vs
actual max anchored-window occupancy: `53 vs 19` (p=199),
`76 vs 31` (p=401) — firing at endpoint anchors needs per-window
occupancy demand `≈2.5–2.8×` the actual maximum occupancy of these
families, before any profile argument. Greedy is the exception
(`31 vs 31`, non-saturating family, endpoint cluster is most of the
set).

## 4. Reading

- **Endpoint anchors: killed as a budget route, with exact
  threshold.** Strip gain is exactly zero (argmax location already
  in strip; cluster floor persists by `cluster_le_stripMaxMult`),
  and the floor is `51–79%` of `B` with threshold occupancy far
  above actual. This is a falsifier for the endpoint-anchor
  per-lag-cap route, not for Joint 2.
- **Weighted anchors: killed in the searched family.** Tightness is
  maximized near uniform/mildly middle-heavy weights — i.e. away
  from the endpoint location information that motivated anchoring.
  The frontier middle §4.2 asked about does not appear at these
  scales; adversarial weight optimization over richer families is
  not ruled out [open], but the direction is wrong: every step
  toward endpoint sensitivity costs tightness monotonically here.
- **All-A / middle anchors remain the only live per-lag-cap route**,
  ratio `0.51–0.58` after strip, required demand excess factor
  `≈1.7–1.9` over actual `J_mid`, and now capped above by the
  occupancy cap sum. Joint-1 demand of that size is neither known
  nor claimed [open].

## 5. Residual [open, exact]

1. **Joint owner-location cap.** Per-lag caps price each lag's best
   location independently; the remaining looseness is that owner
   locations `x_d` cannot simultaneously sit at their argmaxima —
   cross-differences between owner pairs must avoid every spent lag.
   A cap depending on the owner map (not just `(S,W,d)`, region, or
   weights) is the next flip candidate: e.g. charge lags whose
   argmax locations cluster together against the cluster's internal
   lag capacity. Falsifier: a profile-realizing family saturating
   such a cap at all scales.
2. **Joint-1 demand at all-A anchors** with excess `≥ δ·scale`
   against `B_strip`, respecting the occupancy cap. None claimed.
3. Container-dispensed check: constraint yes (caps, floor, threshold
   defined from `A` and endpoints, no kernel/cover scaffold); proof
   no (demand excess open; certificate win condition `9ab < 8`
   exact, unchanged [input]).

Stacked on PR #36 (anchored windows + sharper budget). No
Palomar/upstream/external/new repos. Stack: NT×CO×CA×OC×PR
(spend-once ownership × master cap × strip/weighted instances ×
cluster-floor threshold × renewal profile).
