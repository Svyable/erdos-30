# Erdős #30 — Joint 2 hole sum-frontier coupling (Dec 12)

**Verdict: new definition + exact finite budget proved [Lean]; no uniform
ε, no δ, no D-gap, no coefficient, no Joint-2 claim. Controls show the
budget is loose (ratio ≈ 0.1) on greedy/Erdős–Turán families, so this is
an attack formulation with a named wall, not a near-closure.**
Labels: [Lean] [exact-computation] [open].

## Definition

Sidon `A` (standard unordered-sum form `IsSidonSum`, non-vacuity witness
`{0,1,4,10,12,17}` proved, progression `{0,1,2}` rejected — not the
degenerate difference predicate repaired in PRs #48/#51–#54), cluster
`L ⊆ A` (application: endpoint cluster), hole `x`:

    F_L(x) = (x + L) ∩ (A + A)        (sum-frontier of x over L)

`|F_L(x)|` counts cluster translates of the hole already realised as
sums `x + l = a + b`. It is location data: the homometric pair
`{0,1,4,10,12,17}`, `{0,1,8,11,13,17}` has identical lag multisets but
frontier totals `7 ≠ 5` at `L={0,1}`, `H={2,3,5,6,7,9,14,15}`
[exact-computation], so no translation-invariant lag test computes it.
A point `x ∈ A` has full frontier `|A|` over `L = A`
(`frontier_card_eq_of_mem` [Lean]); the deficit is the sum-blocking
defect of a hole.

## Theorems [Lean: `HoleFrontier.lean`]

- `frontier_inter_card_le_one`: distinct holes share **at most one**
  frontier point. Two shared points give two pairs in `L ⊆ A` at lag
  `x − y`; sum-Sidon identifies them.
- `sum_frontier_card_le`: `Σ_{x∈H} |F_L(x)| ≤ |A+A| + C(|H|,2)` for any
  finite hole set `H` (abstract spine
  `sum_card_le_biUnion_add_choose`: pairwise intersections `≤1`).
- `sum_frontier_card_le_of_subset` (localised): if `x + l ∈ I` for all
  `x ∈ H, l ∈ L`, then `Σ |F_L(x)| ≤ |I| + C(|H|,2)`.
- `sum_frontier_card_le_of_separated`: if `H` is **frontier-separated**
  over `L` (no two distinct holes differ by a lag realised in `L`,
  i.e. `x + l ≠ y + l'`), frontiers are pairwise disjoint and
  `Σ |F_L(x)| ≤ |I|` — no pair term. Endpoint clusters spend many short
  lags, so separated hole sets are forced sparse; that tradeoff is the
  formulation's Joint-2 interface.

## Controls [exact-computation: `check.py`, also under `python3 -O`]

- Positive: homometric totals `7 ≠ 5`; budget + sharing cap verified on
  greedy-25 and Erdős–Turán `p=31, 43` families (Sidon verified in-checker).
- Boundary: `A = H = L = {0,1,4}` saturates `9 = 6 + 3` — pair term
  necessary in general; empty `L`/`H` give `0`; `x ∈ A` full frontier.
- Falsifier: non-Sidon `{0,1,2}`, holes `0,1` share **2** frontier
  points — sharing cap is exactly the Sidon input.
- Diagnostics: localised ratio `Σ|F| / (|I| + C(|H|,2))` is `0.0145 /
  0.0011 / 0.0007` (greedy-25 / ET-31 / ET-43, middle holes, left
  cluster); separated ratio `Σ|F| / |I| ≈ 0.11 / 0.11 / 0.11`, stable
  `≈0.07–0.11` across cluster fractions and hole strips. Frontier per
  hole is well below `|L|` on these families.

## What is NOT proved / exact wall

No profile-forced lower bound on `Σ|F_L(x)|` is proved or claimed, and
the controls do not realise the Joint-1 endpoint/middle profile, so
looseness there neither kills nor supports the formulation at profile
scales. **Wall:** Joint 2 via this route needs one fixed scale at which
the forced profile supplies frontier-separated holes `H` and a short sum
window `I` with `Σ_{x∈H}|F_L(x)| > |I|` (or the pair-term version), i.e.
a frontier lower bound beating separation sparsity. Nothing here
supplies it; per-lag caps, owner coupling (arity 4), and translation
reservoirs do not either — they bound owners, not hole frontiers.

**Next flip (kill or promote):** construct/compute profile-shaped
near-extremal families (endpoint clusters at renewal density + middle
fill) and measure the separated ratio at the profile scale. If it stays
bounded away from `1` (as `≈0.1` on controls), kill this formulation;
if it approaches/exceeds `1`, the flip lemma is exactly the frontier
lower bound above. Do not tune `L/H/I` grids on non-profile families —
that is the dead finer-grid pattern.

## Replay

    lake env lean -DwarningAsError=true research/joint2-hole-frontier/HoleFrontier.lean
    python3 research/joint2-hole-frontier/check.py
    python3 -O research/joint2-hole-frontier/check.py
