# Joint 2 gap-pair (triple) budget — EXACT WALL

**Verdict: EXACT WALL — the triple/gap-pair candidate for Joint 2 is
killed at profile scale. No ε, no δ, no D-gap, no coefficient
claimed. Draft only; no merge, no Palomar, no upstream.**

## Backwards induction (beginner's mind)

Apex: a uniform ε > 0 with every large integer Sidon `A ⊆ [1,N]`
satisfying `|A| ≤ √N + (2√2/3 − ε) N^{1/4}`. Joint 1 (PR #28 spec)
forces near-extremal sets onto the smoothing profile; Joint 2 needs
a shape profile-shaped endpoints plus middle cannot jointly realise.
Endpoint-only cubic is dead (PR #31), translation-invariant quadratic
tests are blind (PR #36/#37), sum-frontier profile-scale is dead
(PR #61), finer symmetric grids are dead. The first untested shape
is higher arity: triples.

## The candidate [Lean: `GapPair.lean`]

For a triple `a < b < c` in a Sidon set, the unordered gap pair
`{b−a, c−b}` determines the triple (`gapPair_injOn_triples`):
ordered-equal gaps collide on the first gap's owner pair; swapped
gaps collide on the span owner pair, and the interior points then
form a reflected pair `b + b' = a + c` unless the gaps are equal.
Consequences, all unconditional, standard unordered-sum Sidon
predicate on `Finset ℕ` (witness `{0,1,4,10,12,17}` proved,
`{0,1,2}` rejected — not the degenerate predicate of PRs #48/#51–#54):

- `triple_card_le`: `A ⊆ [0,W]` Sidon ⟹ `#{triples} ≤ (W/2)·W`.
- `joint_triple_card_le`: endpoint triples (closing in `[0,W]`) and
  separated cross triples (`a < b ≤ W < c`, `c − b > W`) occupy
  disjoint gap-pair regions (`max gap ≤ W` vs `> W`), so
  `#endpoint + #cross ≤ W·N` for `A ⊆ [0,N]` — the joint
  endpoint+middle form, both regions inside one budget.
- Boundary: `A = {0,1,3}`, `W = 3`: one triple, gap pair `(1,2)`,
  budget `3`; missing pairs are exactly `(1,1)` (3-term progression,
  forbidden in any Sidon set) and `(1,3)` (span `4 > W`).
- Falsifier: without Sidon the injection fails —
  `(0,1,3)` and `(0,2,3)` in `{0,1,2,3}` share gap pair `(1,2)`
  (`gapPair_not_inj_without_sidon`).

## Why it cannot flip [exact-computation: `check.py` + `python3 -O`]

On Erdős–Turán families (p = 43, 101, 199) and the greedy endpoint-dense,
`#{triples} / ((N/2)·N)` decays strictly like `1/(3√N)` and the
joint ratio `(#endpoint + #cross)/(W·N)`, `W = round(N^{3/4})`, decays
likewise (exact `Fraction` comparisons in the checker; exhaustive
injection check on all Sidon subsets of `[0,9]`). The budget is
profile-blind by a factor `≍ √N`: it never binds where Joint 1
lives.

## The wall, both sides [written]

An `r`-point gap-tuple budget has capacity `≍ W^{r−1}` (gap tuples
with bounded span) against profile count `≍ W^{r−1} / N^{(r−2)/2}`
(`k ≍ √N` choices of anchor, `r−1` further points at bulk density
`1/√N` in a window of length `W`). Only pair arity `r = 2` binds;
every `r ≥ 3` loses a factor `N^{(r−2)/2}`. So Joint 2 cannot come
from higher-arity configuration counting alone — the flip must stay
at pair level with location (anchored/ordered-window line,
PR #36/#37/#57), where the spend-once budget is exactly at scale.
This kills the arity-escalation lemma shape, not Joint 2 itself.

## NOT proved

- No uniform ε/δ, no D-gap, no coefficient improvement.
- Joint 1 profile forcing and the pair-level Joint 2 defect remain
  open; nothing here bounds `|A|` beyond the trivial triple count.
- Novelty/priority of the gap-pair injection not established
  (internal research brick).

## Next flip

Pair-level, location-sensitive, at exact scale: a budget whose
capacity and profile count agree to `O(1)` factor (as spend-once
does), with a strict joint gain over the separate endpoint/middle
budgets. Arity escalation is retired by this wall.

## QA

Lean core built before PR (`lake env lean -DwarningAsError=true`,
pinned `leanprover/lean4:v4.35.0-rc2`), zero `sorry`/`admit`/
`native_decide`, `#print axioms` standard three only
(`propext`, `Classical.choice`, `Quot.sound`) for every named
declaration; checker positive + falsifier + boundary controls pass
under `python3` and `python3 -O`. Exact-head CI status is reported
in the PR body honestly (pending ≠ green).
