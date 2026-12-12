# Erdős #30 — Svyable Sidon mechanism, assembled (Dec 12)

**Verdict: the full finite mechanism is assembled in one Lean file
with one set of definitions, the bridges between its pieces are
proved, and it is composed with the two-joint spec so that the
remaining content is exactly two explicit open hypotheses. No
uniform ε, no δ, no D-gap, no coefficient, no demand excess for
#30 claimed. ML/OWN = JCO remains the single open gate; container
not dispensed. Internal research, not submission-ready.**
Labels: [Lean] [exact-computation] [input] [open].

Base: `main` @ `58aedc1`. Sources (merged): anchored window PR #36,
sharper budget PR #37, threshold budget PR #39, middle budget
PR #35, two-joint spec PR #28. Proof bodies restated/adapted in
one namespace `SidonMechanism` (research files are not library
modules, so they cannot be imported); new bridge/composition
theorems are proved here.

## 0. Definition correction (audit finding)

The merged stack's `IsSidonDiff` states
`a-b = c-d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)`. The second disjunct is
wrong: with `a=b=x`, `c=d=y`, `x≠y`, both differences are `0` but
neither disjunct holds, so the hypothesis is **unsatisfiable for
every |A| ≥ 2** and the merged finite statements are vacuous as
literally stated for nontrivial `A` (proofs are fine — every use
goes through `owner_unique` with positivity killing the second
case). This file corrects the second disjunct to `(a=b ∧ c=d)`,
equivalent to the sum form; no proof changes; non-vacuity
`isSidonDiff_exA/exB` [Lean, decide]; fc transfer
`isSidonDiff_image_ofNat` [Lean]. The merged files themselves
still carry the flawed definition — fixing them is a follow-up
for Sven's call, not done here.

## 1. What is proved [Lean: `Mechanism.lean`]

Finite budgets, all at one scale `W`, Sidon `A`, disjoint
`L, R, M ⊆ A`, anchors `S`:

- Middle spend-once: `e_L + e_R + q + slack = W`
  (`middle_budget_eq_add_slack`), shortfall dichotomy, block
  budget `Σ C(nᵢ,2) ≤ W`, width pricing `m² ≤ K(2W+m)`.
- Anchored: `J ≤ |S|·W`, `J = Σ_{short pairs} μ_S`, lag-multiset
  blindness witness (`J = 3 ≠ 2` on the homometric pair).
- Sharper: `J_mid ≤ B = Σ_{d∈[1,W]\spent} M_d`, exact slack split
  `B = J_mid + unseen + locgap`, `B ≤ (W−|spent|)·|S|`.
- Threshold: master per-lag cap; strip budget `J_mid ≤ B_strip ≤ B`;
  weighted budget for every `w`; occupancy cap `C(M_d,2) ≤ W−d`
  summed; cluster floor `|C|·#{d ≤ W−diam, unspent} ≤ B` and the
  demand-threshold no-go (demand ≤ floor cannot fire).

New bridges [Lean, this file]:

1. `spentDiffs_eq_union_shortDiffs`, `card_spentDiffs`,
   `card_unspent_eq`: the sharp budget's spent set **is** the
   middle budget's endpoint spend, and
   `|[1,W]\spent| = q + slack` exactly — `B` sums `M_d` over the
   lags the middle owns plus the lags nobody owns.
2. `q ≤ J_mid` under the explicit hypothesis that anchors see
   every middle-touching pair; `J_mid ≤ |S|·q` unconditionally.
3. `mechanism_assembly`: one master theorem packaging all of the
   above under explicit hypotheses (strip location, `S ⊆ A`,
   anchor cluster). `mechanism_dichotomy`: middle and anchored
   demands pay excess as shortfall simultaneously; sub-floor
   demand cannot fire the anchored side.
4. `isSidonDiff_image_ofNat`: fc sum-form `IsSidon` on `ℕ`
   transfers to difference form on `ℤ`; admissible sets feed the
   mechanism with no normalization change.
5. Composition: `FiniteExcessWitness δ dval` pins the defect
   value to normalized shortfall `(D − J_mid)/W` of explicit data
   with demand `D ≥ B + Δ`, `δ ≤ Δ/W`;
   `le_of_finiteExcessWitness` (budget ⇒ `δ ≤ dval`),
   `joint2_of_finite_excess`, and
   `target_of_joint1_and_finite_excess`: Joint 1 [open] + uniform
   finite excess [open] ⇒ pinned Target. Two-joint compression
   (qualitative ⇔ uniform defect) restated from PR #28.

## 2. Locgap route: killed, not used [input]

`B − J_mid = unseen + locgap` is exact accounting, not a lower
bound. No quantization/lower bound on `locgap` is proved or used
anywhere in the assembly: a `FiniteExcessWitness` must beat the
**whole** budget `B`, unseen and locgap included. That is the
honest price of the gate and why supplying witnesses uniformly
is open. Endpoint-anchor per-lag caps are threshold-blocked by
the cluster floor (§1); strip/weighted sharpenings did not flip
the budget at searched scales (PR #39 [exact-computation]).

## 3. Exact computation [exact-computation: `mechanism_check.py`]

`-O`-safe (explicit raises). Positive: all 463 Sidon subsets of
`[0,11]`, 6,949 mechanism checks (middle identity, spent
identity, `|unspent| = q+slack`, `J_mid ≤ B_strip ≤ B`, slack
split, `J` identity/budget, weighted, occupancy, floor,
`q ≤ J_mid ≤ |S|q` when applicable), plus greedy-40 spot checks.
Falsifier: non-Sidon `{0,…,5}` produces 8 violations (checker can
fail); mutated budget `B−1` detected at the equality case.
Boundary: `W=0`, empty anchors/middle, equality `A={0,1}` slack
0, homometric `J 3≠2`, candidate-max cross-checked vs brute
force. Evidence only; no rate claimed.

## 4. Residual [open, exact]

1. **Joint 1** [open]: ceiling-approaching admissible sequences
   force `P → 0` and `d → 0` for the pinned interfaces (endpoint
   **and** middle profile; endpoints alone are insufficient).
2. **Uniform finite excess** [open]: one fixed `δ > 0` such that
   profile-small (`P < δ`) large admissible sets supply a
   `FiniteExcessWitness δ (d N A)` — demand beating the full
   budget `B` by `Δ ≥ δW` at the chosen scale/anchors, with `d`
   pinned to the normalized shortfall. By §1.5, (1)+(2) ⇒ Target;
   by the compression lemma this is Joint 2 in uniform form.
   Nothing here supplies (2): at endpoint anchors the cluster
   floor blocks it, at all-A/middle anchors demand would need to
   beat actual `J_mid` by a factor ≈1.7–1.9 at searched scales
   (PR #39), and owner-location coupling (the remaining
   looseness: argmaxima cannot be simultaneously realized) is
   not in this file.
3. Container-dispensed check: constraint yes (all quantities
   defined from `A`, endpoints, anchors; no kernel/cover
   scaffold); proof no (both hypotheses above open; certificate
   win condition `9ab < 8` exact, unchanged [input]).

Draft PR only. No Palomar/upstream/external/new repos.
Stack: NT×CO×CA×OC×PR (spend-once ownership × master cap ×
anchored/threshold budgets × excess-to-defect composition ×
renewal profile).
