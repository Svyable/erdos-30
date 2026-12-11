# Erdős #30 bulk-touch uniform — attack report (Dec 11)

**Verdict: no uniform ε, no δ, no coefficient improvement claimed.
ML/OWN = JCO remains the single open gate.** New exact content:
(i) sharpened finite counting core (Lean, exit 0, standard axioms) showing
counting alone forces only `O(N^{1/4})` bulk owners, not `Θ(√N)`;
(ii) internal-owner triple/alignment formulation with exact profile range
coefficient `F(τ) = (1+τ)e^{-τ}`, killing range-only internal pricing;
(iii) gap-embedding exact computation realising the present horn with
~all-bulk owners at maximal `k`, paid in `d_N`/`v_N` excess — present horn
without profile class `𝒫` is cheap. Residual is owner-location alignment
in `𝒫`, stated exactly in §5.

Labels: [Lean] [proved-written] [exact-computation] [input] [killed] [open].
Inputs: wrap dichotomy C-WRAP (PR #17), owner-transversal OT ⟺ ML/OWN and
naive-form kill (PR #20, this branch stacks on it), quadrant identity
`d_N + v_N = 1 - c_N + o(1)`, `budget = 1 - 2√2/3`, renewal profile
`ν = ½ dU`, `U(τ) = e^τ` for `τ ≤ 1`, `|L_τ| = (U(τ)/√2 + o(1))N^{1/4}`,
`M* = √2 N^{3/4}`, `H = N^{3/4}` [inputs, not re-proved]. Referee
corrections carried: `C*` limsup-only; `2√2/3` source chain CHO refereed /
Hou–Zhao arXiv / Umaru Palomar Lean-verified, not peer-reviewed; quadrant
is an additive identity, both summands `≥ 0`.

Notation: `W_τ` wrap values of end clusters `L_τ, R_τ`, `w = |L_τ| ≈ |R_τ|`,
`Δ` positive differences, present `P = |W_τ ∩ Δ|`, internal owners
`T_L = |W_τ ∩ Δ⁺(L_τ)|`, `T_R` likewise, bulk owners
`B = |W_τ ∩ bulkTouchDiffs|` (owner touches `A ∖ (L_τ ∪ R_τ)`; cross-cluster
owners excluded by separation [input PR #20], so `P = T_L + T_R + B` by
owner uniqueness).

## 1. Sharpened finite core [Lean: BulkTouch.lean]

Self-contained, toolchain v4.35.0-rc2, **EXIT=0, axioms
propext/Classical.choice/Quot.sound only, zero sorry** (printed in file).
Not in lake `defaultTargets` (same shape as PR #17/#20); standalone check
against the repo Mathlib build. Internal brick only, not submission-ready.

- `card_posDiffs_eq_choose`: Sidon `S` ⇒ `|Δ⁺(S)| = C(|S|,2)` exactly.
  Sharpens PR #20's `2|Δ⁺(S)| ≤ |S|²` by exactly the diagonal.
- `card_image_add_LR`: disjoint `L,R ⊆ A` Sidon ⇒ `|L + R| = |L||R|`
  (sum transversal; equivalently `s = b - (N-r)` has ≤1 representation).
- `present_le_choose_add_bulk`:
  `P ≤ C(|L|,2) + C(|R|,2) + B`. At `|L| = |R| = w`:
  **`P ≤ w(w-1) + B = |W| - w + B`**, so counting forces only
  `B ≥ P - w(w-1)`; present density `→1` is counting-compatible with
  `B = O(w) = O(N^{1/4}) = o(√N)`.
- `card_internal_le_pairs`: `T_L ≤ #{(l,a) ∈ L×L : l + a ≤ s_L}` when
  `L ⊆ (-∞, s_L]`, `R ⊆ (-∞, N)`. Map `u ↦ (l,a)` from wrap pair `(l,r)`
  and owner `(a,b)`: `l + a + (N-r) = b`, injective since
  `b + r = a + l + N` determines `(b,r)` by the sum transversal.

**Kill [killed]: bulk-count forcing.** Any argument using only
`(P, internal capacity, B)` cannot yield `v_N - budget ≥ δ`: `B` enters
`d_N, v_N` only through `P`, and quadrant additivity permits
`P = |W|`, `B = Θ(√N)` (or even `O(N^{1/4})`), `d_N → 0`, `v_N → budget`
simultaneously at the counting level. The mechanism, if any, must price
owner *locations* against the profile, not owner count. This closes the
count-only reading of "bulkTouchDiffs forces v-excess"; OT itself [open]
is untouched.

## 2. Internal alignment: exact form + range coefficient [proved-written]

Write `R' = {N - r : r ∈ R_τ}`, so `W_τ = L_τ + R'` (as sets, `|W_τ| = w²`
by wrap injectivity [input]).

**Alignment identity.** `T_L = Σ_{s ∈ S} r_{L+L}(s)` where
`S = L_τ - R'`, `r_{L+L}(s) = #{(l,a) ∈ L_τ² : l + a = s}`.
*Proof.* `u ∈ W_τ ∩ Δ⁺(L_τ)` has unique wrap pair `(l,r)` and unique
owner `(a,b)`, giving a solution of `l + a + (N-r) = b`; conversely every
solution gives `u = l + (N-r) = b - a ∈ W_τ ∩ Δ⁺(L_τ)`, and uniqueness on
both sides makes this a bijection. Counting solutions by `s = l + a =
b - (N-r)`: `T_L = Σ_s r_{L+L}(s) r_{L-R'}(s)`, and `r_{L-R'}(s) ≤ 1`
since `b - (N-r) = b' - (N-r') ⇔ b + r = b' + r'` (sum transversal,
[Lean] above). ∎ Symmetrically `T_R = Σ_{t ∈ R'-L} r_{R'+R'}(t)` [written].

So internal owners are exactly the alignment of the Sidon sumset `L+L`
(`r ∈ {0,1,2}`, support `w(w+1)/2`, energy `Σr² = 2w² - w`) with the
transversal `S` (`|S| = w²`). Cauchy–Schwarz gives `T_L ≤ √(2w²·w²) =
√2 w²`: the energy threshold is exact, no margin — alignment deficit is
the same gate priced as additive combinatorics, not a softer one.

**Range coefficient.** By `card_internal_le_pairs` [Lean],
`T_L ≤ #{(l,a) : l + a ≤ τM*}`. In `𝒫`, scaled cluster points have law
`X` with atom `P(X=0) = e^{-τ}` and density `e^{x-τ}` on `(0,τ]`
(`τ ≤ 1`, from `ν = ½dU`, `U = e^x`), so
`T_L ≤ (F(τ) + o(1))w²`, `F(τ) = P(X+Y ≤ τ) = (1+τ)e^{-τ}`:
atom–atom `e^{-2τ}`, atom–cont `2e^{-τ}(1-e^{-τ})`, cont–cont
`τe^{-τ} - e^{-τ} + e^{-2τ}`; sum `(1+τ)e^{-τ}`. `F` decreasing
(`F' = -τe^{-τ}`), `F(1/(2√2)) = 0.9504…`, `F(1) = 2/e = 0.7358…`.
Same for `T_R`. Hence `T_L + T_R ≤ (2F(τ)+o(1))w²` with
`2F(τ) ≥ 4/e > 1` on `(0,1]`.

**Kill [killed]: range-only internal pricing.** The pair-sum range bound
cannot force `B = Θ(√N)`, let alone `δ`, at any admissible
`τ < 1/(2√2)` (there `2F ≥ 1.90`). Sub-wrap variant
(`u ≤ βH`, `β < 1`, internal bound `P(X+Y ≤ τ, X ≤ β/√2)` vs count
`P(X+Y ≤ β/√2)`): grid minimum of `2·internal/count` over
`τ ∈ (0,1], β ∈ (0,1]` is `1.88` [exact-computation, numeric grid —
evidence, not proof]. Alignment must use exact value coincidence
`L+L ∋ s ∈ S`, not ranges.

## 3. Gap embedding: present horn realised, paid in d/v [exact-computation]

`research/bulk-touch/gap_embed.py` (+ `results.json`), replayable.
Bose–Chowla `A ⊂ [0,N)`, `k = p`, best end-clustered translate, embedded
in `[0,N+s)` with left/right gap split optimised for `v_N` at fixed total
gap `s` (present density depends only on `s`: `W_s = W + s`). Exact Sidon /
present / owner counts; float `c_N, d_N, v_N` boxcar.

| p | N | w | base present | mean present density over `s ≤ N^{3/4}` | best gap (present ≥98%, min v-excess) |
|---|---|---|---|---|---|
| 101 | 10200 | 7 | 0/49 | 0.857 | s=15: present 49/49, owners int/bulk/cross 4/45/0*, c=-0.007, d=0.486, v-budget=0.412, endpos 288/362, H=1016 |
| 199 | 39600 | 10 | 0/100 | 0.923 | s=76: present 98/100, c=-0.013, d=0.320, v-budget=0.599, endpos 1115/1179, H=2811 |

(*owner split at the min-v split; across the five best full-present
gaps internal owners ≤4/49, bulk ≥45/49; p=199 best gap 0/98/0.) Only 7/1015 (p=101) resp. 43/2808 (p=199)
gaps reach present ≥98%.

Reading: present density `1` with ~all-bulk owners at maximal `k`
(`c ≈ 0`) is realised at scale — the naive present horn is not merely a
small-`N` artefact (extends PR #20's `N ≤ 3000` kill). It is **not** a
`𝒫` falsifier: `d_N ≈ 0.49/0.32` and `v_N - budget ≈ 0.41/0.60` do not
tend to `0`, end-cluster width is `Θ(H)` not `o(H)` (no atom), and
`c → 0`, not saturation. The deficit is paid exactly where OT's second
horn says it must be. Builder/embedding failure to reach `𝒫` is not
obstruction evidence.

## 4. Adversarial ledger

- C-WRAP(τ) [input]: falsifier needs present density `→1` at every fixed
  `τ < 1/(2√2)` with `v_N → budget`.
- C-BULK-COUNT [killed §1]: bulk owner count alone prices nothing;
  `B = O(N^{1/4})` counting-compatible with present density `→1`.
- C-RANGE [killed §2]: pair-sum range bound `2F(τ) > 1` on `(0,1]`;
  sub-wrap grid ratio `≥1.88` numeric.
- C-ALIGN [new constraint]: any `𝒫` falsifier must realise
  `T_L + T_R + B = (1-o(1))w_τ²` where `T_L = Σ_{s∈S} r_{L+L}(s)`,
  `T_R = Σ_{t∈-S} r_{R'+R'}(t)`, `S = L_τ - R_τ'`, each `T ≤ F(τ)w²`,
  and bulk owners are short pairs (`u ≤ 2τM*`) touching the bulk.
  Either near-maximal sumset/transversal alignment at both ends, or
  `Θ(w²)` bulk owners whose locations must match profile density.
- Container-dispensed check: **constraint yes** (C-ALIGN is defined from
  `A` itself, no kernel/cover scaffold), **proof no** (no mechanism yet
  excludes C-ALIGN; model-B container also not dispensed, ML-DUAL open,
  best exact `9ab-8 = +4.38e-5` [input]).
- Failed attempts leave C-ALIGN; candidate-only losses elsewhere are
  tests, not class evidence.

## 5. Residual / next flip lemma [open, exact]

Prove `∃τ ∈ (0,1/(2√2)), δ > 0` such that in `𝒫`, for large `N`:
`T_L + T_R + B ≤ (1-δ)w_τ²` **or** `v_N - budget ≥ δ`
(equivalent to OT/ML-OWN by C-WRAP + quadrant additivity [input]).
By §1–§2 this cannot come from count or range; the two live mechanisms:
(a) alignment deficit `T_L + T_R ≤ (1-δ)w² - B` via exact coincidence
structure of `L+L` vs `S` under profile density (energy threshold is
exact, so this needs profile input beyond Sidon energy); or
(b) bulk-owner location pricing: `B = Θ(w²)` short bulk pairs with
differences in `W_τ` force window-count variance excess at scale `τM*`
unless owner endpoints follow `ν`-density — quantify or kill by a `𝒫`
family with present density `→1` and `v_N → budget` (kills ML/OWN).
No `δ/ε`/coefficient claimed. No Palomar/upstream/external/new repos.
Draft PR stacked on PR #20; do not merge as certified landing
(Lean not in lake targets).
