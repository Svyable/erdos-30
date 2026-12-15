# Erdős #30 — Joint 2 frontier: profile-scale kill (Dec 12)

**Verdict: the PR #59 sum-frontier flip is killed at profile scale, by a
factor of two [Lean + exact-computation]. No uniform ε, no δ, no D-gap,
no coefficient, no Joint-2 claim. Stacked on PR #59
(`research/joint2-hole-frontier-dec12`); internal research, not
submission-ready.**
Labels: [Lean] [exact-computation] [written] [open].

## The flip that dies

PR #59 defined `F_L(x) = (x + L) ∩ (A + A)`, proved the separated budget
`Σ_{x∈H}|F_L(x)| ≤ |I|` for frontier-separated holes with translates in a
sum window `I`, measured separated ratio `≈ 0.11` on greedy/Erdős–Turán
families, and named the kill-or-promote test: construct profile-shaped
near-extremal families and measure the separated ratio at profile scale
(window `ℓ ≍ N^{3/4}`, aligned `x + L ≈ N` where sum density peaks);
bounded away from `1` kills the formulation, approaching `1` names the
flip lemma `Σ|F_L(x)| > |I|`.

## Mechanism: ordered-pair doubling [Lean: `ProfileKill.lean`]

Separated frontiers are disjoint subsets of the *realised sums*
`(A+A) ∩ I`, not merely of `I`
(`sum_frontier_le_sumset_inter_of_separated`), and realised sums carry
two ordered representations each, except diagonal sums `2a`:

```
2·|(A+A) ∩ I| ≤ repCount A I + |A|,
repCount A I = #{(a,b) ∈ A×A : a+b ∈ I}
             = Σ_{a∈A} |A ∩ (I−a)|        (repCount_eq_sum_filter)
```

(`two_mul_card_sumset_inter_le_repCount_add_card`; no Sidon hypothesis
needed — representations pair up by swapping coordinates. This is the
midpoint-pairing content: average ordered representation count, not
window size, is the real budget.) Under the explicit averaged-profile
hypothesis `repCount A I ≤ |I| + E` — reflected interval counts
`|A ∩ (I−a)|` averaging to the uniform prediction, total error `E` —

```
2·Σ_{x∈H}|F_L(x)| ≤ |I| + E + |A|     (frontier_kill_of_rep_budget)
```

so separated ratio `≤ 1/2 + (E+|A|)/(2|I|)`, and `≤ 3/4` already when
`2(E+|A|) ≤ |I|` (`frontier_ratio_le_three_quarters`, finite form, no
asymptotics). Contrapositive (`flip_requires_rep_failure`): a flip
`Σ|F_L(x)| > |I|` forces `2|I| < repCount A I + |A|` — the averaged
profile must fail by a factor of two. The frontier route has no
independent flip; it collapses to the profile itself. **Container
dispensed?** The budget is defined from `A` itself; the kill shows this
particular container (frontier vs window) was a factor-2-loose
repackaging of representation density, not a new constraint.

## Profile families [exact-computation: `check.py`, also under `python3 -O`]

Sidon verified exactly in-checker for every family. Bose–Chowla
(`k = p`, `N = p²−1`, `k/√N = 1.000`) is the extremal profile family;
the endpoint-shifted variant is the cyclic shift maximising endpoint
count (excess `11.9 ≈ 1.18·N^{1/4}` at `p=101`, profile-shaped endpoint
fluctuation); Erdős–Turán and the two-block quadratic ruler are
controls.

Max over all length-`ℓ` windows, `ℓ = N^{3/4}`:

| family | max sum density | max repCount/ℓ |
|---|---|---|
| Bose–Chowla p=43 | 0.475 | 0.947 |
| Bose–Chowla p=101 | 0.518 | 1.033 |
| Bose–Chowla p=199 | 0.497 | 0.991 |
| Bose endpoint-shifted p=101 | 0.528 | 1.052 |
| Erdős–Turán p=101 / 199 | 0.253 / 0.250 | 0.504 / 0.500 |
| two-block ruler p=101 | 0.123 | 0.246 |

Sum density caps at `≈ 1/2`, `repCount/ℓ ≈ 1`, exactly the profile
prediction — the ceiling for *any* separated ratio with such a window
is `≈ 1/2`, before packing losses.

Aligned separated ratio (greedy max-weight separated holes, seeded
restarts; separation and the Lean inequality verified numerically):

| config | fill `|H||L|/|I|` | avg frontier/`|L|` | separated ratio |
|---|---|---|---|
| Bose p=101 L-left + H-right | 0.228 | 0.458 | 0.141 |
| Bose p=101 L-mid + H-mid | 0.315 | 0.449 | 0.192 |
| Bose p=199 L-left + H-right | 0.240 | 0.482 | 0.148 |
| Bose p=199 L-mid + H-mid | 0.229 | 0.485 | 0.147 |
| Bose p=199 L-left + H-mid (unaligned) | 0.252 | 0.226 | 0.085 |

Two independent losses: frontier per hole `≈ |L|/2` (sum-density cap,
the Lean mechanism) and translate filling `≈ 0.23–0.32` (packing a
sparse cluster). Even perfect filling cannot beat `≈ 1/2`.

## Scale boundary / falsifiers

- **Positive control:** at `ℓ = N^{1/4}` Bose p=199 max sum density is
  `0.929`, `repCount/ℓ = 1.857` — the kill is scale-specific, not
  universal. That regime cannot host the flip: a cluster with
  `|L| → ∞` has `diam L ≥ |L|(|L|−1)/2` (distinct positive differences
  [written]; verified on all computed clusters), forcing `|I| ≥ diam L`
  up to profile scale, while the profile count in an `N^{1/4}` endpoint
  window is `O(1)`.
- **Boundary saturation:** `A={0,2,3}`, `L={2,3}`, `H={1}`, `I={3,4}`
  attains separated ratio exactly `1` with `repCount = 3 > |I| = 2`
  [Lean example + checker]. The profile hypothesis is essential; there
  is no unconditional kill.
- **Definition hygiene:** `IsSidonSum` standard unordered-sum form,
  witness `{0,1,4,10,12,17}` proved, `{0,1,2}` rejected — not the
  degenerate difference predicate of PRs #48/#51–#54.

## Residual [open, exact]

1. Deriving `E = o(|I|)` (averaged reflected interval counts) from
   Joint 1 at `ℓ ≍ N^{3/4}`. This is now the *only* content the
   frontier formulation ever had; it belongs to Joint 1, not Joint 2.
2. Joint 2 proper is untouched: middle short-distance spend-once
   budget (PR #28/#29 line) remains the mechanism; frontier/window
   counting is retired — do not tune `L/H/I` grids further.

## Replay

    lake env lean -DwarningAsError=true research/joint2-frontier-profile/ProfileKill.lean
    python3 research/joint2-frontier-profile/check.py
    python3 -O research/joint2-frontier-profile/check.py
