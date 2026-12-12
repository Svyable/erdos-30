# Erdős #30 — Joint 2 middle budget + width-priced partition (Dec 11)

**Verdict: no uniform ε, no δ, no coefficient for #30 claimed.
ML/OWN = JCO remains the single open gate; container not dispensed.**
Labels: [Lean] [proved-written] [exact-computation] [input] [open].
Inputs: PR #24 (C-ALIGN shell deficit, scale-selection residual),
PR #26 (scale selection without width killed, `c(W)=O(1/log W)`,
`W=D/m²`), PR #28 (two-joint spec: `P`, `d` independent interfaces,
Joint 1/2 open), PR #29 (width-priced dyadic shell
`Ω(m²/(log W)²)` internal deficit; cross-term lemma
`deficit ≥ c·m²/log(2+W)` open). This note is stacked on PR #28 and
attacks the Joint-2 side: count the middle short distances after the
endpoints have spent theirs, each distance spendable once.

## 1. Spend-once budget [Lean: `MiddleBudget.lean`]

For Sidon `A` (difference form) and pairwise disjoint `L, R, M ⊆ A`,
threshold `H`:

- `middle_budget_le`:
  `|Δ⁺(L) ∩ [1,H]| + |Δ⁺(R) ∩ [1,H]| + #{middle-touching pairs,
  difference ≤ H} ≤ H`.
  Mechanism is owner uniqueness only: a middle-touching pair's
  difference cannot equal an endpoint-internal difference (the owner
  pair would be simultaneously inside `L`/`R` and touching `M`), and
  middle pairs have pairwise distinct differences
  (`card_middleDiffs_eq`, `disjoint_shortDiffs_middleDiffs`).
- `middle_budget_eq_add_slack`: exact identity, endpoint spend +
  middle pairs + slack `= H`, slack = short distances spent by
  neither class (missing lags + any `L`–`R` cross lags `≤ H`).
  Saturation is therefore a precise finite statement, not an
  asymptotic slogan.

## 2. Finite Joint-2 dichotomy [Lean, conditional]

`shortfall_ge_excess`: if a profile argument demands endpoint spend
`≥ E` and middle pairs `≥ Q` with `E + Q ≥ H + Δ`, then
`(E − endpoint spend) + (Q − middle pairs) ≥ Δ`. Both demands cannot
saturate when they exceed the budget; the excess is paid as shortfall
on at least one side, quantitatively.

**Exact label.** This does not prove Joint 2 of PR #28. The demands
`E, Q` are hypotheses. The open content is now pinned to one
inequality: the forced endpoint+middle profile (Joint 1, `P → 0`)
must supply demands with `E + Q − H ≥ δ·H` for one fixed `δ > 0`
(at the relevant scale `H`), with endpoint shortfall controlled by
`P` and middle shortfall feeding `d`. Supplying that excess is
equivalent in difficulty to Joint 2 itself; no `δ` is claimed.
What is gained: any future profile lower bound on middle short pairs
(e.g. window-occupancy pigeonhole, §3) plus endpoint spend converts
mechanically, with no slack lost, into a `P`-or-`d` defect.

Scaling remark [proved-written]: at `H ≍ √N` endpoint-internal spend
is lower order (`e/H → 0` on the profile scale, cf. §4), so the
excess must come essentially from middle pair demand `Q > H − e`,
i.e. profile-predicted middle short pairs exceeding the number of
spendable distances. At `H ≍ N^{3/4}` the middle already spends most
of the budget on Bose–Chowla (§4). Either way the budget identity is
scale-free; choosing the scale where profile demand exceeds `H` is
the mathematical content, and it is open.

## 3. Block budget and width pricing [Lean]

- `sum_choose_le_of_diam_le`: pairwise disjoint subclusters of `A`,
  each of diameter `≤ H`, satisfy `Σᵢ C(|Sᵢ|,2) ≤ H` (disjoint
  difference sets, exact capacity `C(n,2)`, all inside `[1,H]`).
  Endpoint clusters + middle windows are the intended blocks: middle
  window occupancy lower bounds `nᵢ` convert directly into spend
  `Σ C(nᵢ,2)` against the same budget `H`.
- `width_priced_partition`: an `m`-point cluster partitioned into `K`
  subclusters of diameter `≤ H` satisfies `m² ≤ K·(2H + m)`
  (block budget + Cauchy). Width is priced: at scale `H`, at least
  `m²/(2H+m)` windows are needed.

**Label warning (scale selection).** §3 prices width in the
window-count sense only. It is not the C-ALIGN deficit of PR #24
(prefix tail minus whole-atom shell), does not revive the uniform
scale-selection lemma killed in PR #26, and does not prove the
cross-term `c·m²/log(2+W)` deficit left open in PR #29. The three
width statements are distinct: falsifier upper rate `O(1/log W)`
[#26], shell square rate `Ω(1/(log W)²)` internal [#29], window
price `K ≥ m²/(2H+m)` [here]. Closing C-ALIGN still needs the
cross-term lemma or coexistence pricing of large `W` in profile
class `𝒫` against `d_N/v_N`.

## 4. Exact computation [exact-computation]

`budget_check.py` (+ `results.txt`), Sidon property asserted exactly.
`L, R` = endpoint windows of width `X ≈ N^{3/4}/2`, `M` = rest;
`e` = endpoint spend, `q` = middle-touching short pairs,
slack `= H − e − q` verified equal to missing lags + cross lags.

| family | H | e/H | q/H | slack/H |
|---|---|---|---|---|
| Bose–Chowla p=101 | N^{3/4}=1008 | 0.065 | 0.849 | 0.086 |
| Bose–Chowla p=199 | N^{3/4}=2793 | 0.032 | 0.923 | 0.045 |
| Bose–Chowla p=101 | √N=101 | 0.178 | 0.802 | 0.020 |
| Bose–Chowla p=199 | √N=198 | 0.152 | 0.849 | 0.000 |
| greedy m=80 | N^{3/4}=1402 | 0.181 | 0.364 | 0.455 |

Reading: near-extremal Bose–Chowla nearly saturates the budget
(slack/H small, →0 at `H=√N` in this range), with the middle doing
most of the spending — consistent with Joint 2 needing the middle,
and with endpoint-only arguments being insufficient (PR #28 endpoint
counterexample). Greedy sets leave large slack. Evidence only; no
rate or `δ` claimed from computation.

## 5. Residual [open, exact]

1. **Demand excess (Joint 2 core).** From `P → 0` (Joint 1 profile),
   prove demands `E, Q` at some scale `H = H(N)` with
   `E + Q − H ≥ δ·H`, fixed `δ > 0`, endpoint shortfall `= o(H)` or
   controlled by `P`, middle shortfall feeding `d`. By §2 this is
   exactly a uniform defect; by PR #28 compression it is exactly
   Joint 2. Nothing here proves it.
2. **Cross-term scale selection** (PR #29 residual, unchanged):
   `deficit(q,t) ≥ c·m²/log(2+W)` or a square-rate Sidon family;
   in `𝒫`, additionally `W = O(1)` or coexistence pricing.
3. Container-dispensed check: constraint yes (budget/demands defined
   from `A` itself, no kernel/cover scaffold); proof no (demand
   excess and cross-term both open; certificate win condition
   `9ab < 8` exact, unchanged [input]).

Draft only. No Palomar/upstream/external/new repos. Stack:
NT×CO×CA×OC×PR (11B75/11N37 × spend-once difference budget ×
boxcar-scale slack × adversarial demand excess × renewal profile).
