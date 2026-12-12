# Erdős #30 C-ALIGN deficit — shell scale-selection attack (Dec 11)

**Verdict: no uniform ε, no δ for #30, no coefficient improvement claimed.
ML/OWN = JCO remains the single open gate; container not dispensed.**
New exact content: (i) finite shell-deficit + difference-budget core
[Lean, `BulkTouch.lean` additions]; (ii) profile-density reduction of
C-ALIGN to a finite scale-selection inequality for Sidon atom clusters
[proved-written modulo inputs]; (iii) kills of single-threshold,
full-cluster-integral, shell-integer, and distribution-only pair-count
pricing [proved-written / exact-computation]; (iv) exact computation on
actual Sidon clusters showing shell deficit coefficient ≥ 0.25 in the
tested families, while the non-Sidon multi-scale distribution family
decays like `~2/k` — pinpointing Sidon difference-disjointness, not
profile density alone, as the essential missing input [exact-computation].
Residual is the scale-selection lemma in §5, stated exactly. Even if
proved, it gives alignment deficit `T_L + T_R ≤ (1-δ)w²` and
`B = Θ(w²)` bulk owners only; bulk-owner *location* pricing against
`v_N` remains open (gap embedding, PR #24 §3, has `B ≈ |W|` paid in
`d_N/v_N`, so `B = Θ(w²)` alone prices nothing).

Labels: [Lean] [proved-written] [exact-computation] [input] [killed]
[open]. Inputs as in `research/BULK-TOUCH.md`: C-WRAP (PR #17),
owner-transversal OT ⟺ ML/OWN (PR #20), quadrant identity
`d_N + v_N = 1 - c_N + o(1)`, `budget = 1 - 2√2/3`, renewal profile
`ν = ½ dU`, `U(τ) = e^τ` (`τ ≤ 1`), `|L_τ| = (e^τ/√2 + o(1))N^{1/4}`,
`M* = √2 N^{3/4}` [inputs, not re-proved]. Referee corrections carried:
`C*` limsup-only; `2√2/3` source chain CHO refereed / Hou–Zhao arXiv /
Umaru Palomar Lean-verified, not peer-reviewed; quadrant is an additive
identity, both summands `≥ 0`.

Notation as in BULK-TOUCH.md, plus: atom clusters `L₀ ⊆ L_τ`,
`R₀' = {N-r : r ∈ R₀}`, `R₀ ⊆ R_τ`, of size `m = (α+o(1))w`,
`α = e^{-τ}`, contained in `[0, D]`, `D = o(M*)` [input: profile atom].
Subclusters `L_q, R_q'` = smallest `⌈qm⌉` points, `q ∈ [1/2, 1]`,
`S_q = max L_q + max R_q'`, wrap subfamily `W_q = L_q + R_q'`
(distinct sums, `|W_q| = ⌈qm⌉²` by sum transversal [Lean, PR #24]).

## 1. Finite shell core [Lean: BulkTouch.lean additions]

Standalone file, toolchain v4.35.0-rc2, not in lake `defaultTargets`
(same shape as PR #17/#20/#24); internal brick only, not
submission-ready. New theorems:

- `posDiffs_disjoint_of_disjoint`: disjoint subclusters `S₁, S₂` of a
  Sidon set have disjoint positive-difference sets `Δ⁺(S₁), Δ⁺(S₂)`
  (owner uniqueness).
- `sum_card_posDiffs_le`: for pairwise disjoint subclusters,
  `Σᵢ |Δ⁺(Sᵢ)| ≤ |Δ⁺(A)|` — the **difference budget**. Dyadic location
  shells of an atom cluster cannot each spend fresh shell capacity;
  congruent multi-scale clusters repeat differences and are not Sidon.
- `shell_deficit_le_bulk_add_missing`: for subclusters `L₁ ⊆ L`,
  `R₁ ⊆ R`, wrap values `W₁` bounded by `S`, any threshold `t`:
  `#{u ∈ W₁ : u > t} ≤ |W ∩ bulkTouchDiffs| + |W₁ ∖ Δ(A)|`
  `+ |Δ(L) ∩ (t,S]| + |Δ(R) ∩ (t,S]|`.
  A shell deficit `tail - shell_L - shell_R ≥ δw²` at some
  subcluster scale/threshold therefore forces `Θ(w²)` bulk owners,
  modulo missing present.

## 2. Profile-density reduction [proved-written modulo inputs]

In profile class `𝒫` with present density `→ 1` (C-WRAP falsifier
horn), missing present in `W_q` is `o(w²)`. Internal shell capacity
splits atom/cont: `|Δ(L_τ) ∩ (t,S_q]| ≤ |Δ(L₀) ∩ (t,S_q]| + o(w²)`,
and similarly for `R`, because `S_q ≤ 2D = o(M*)` and cont-involved
pairs with difference `≤ S_q` are `o(w²)`: cont–cont pairs have scaled
`|X-Y| = o(1)` under bounded density `e^{x-τ}` on `(0,τ]`, fraction
`o(1)`; atom–cont pairs force the cont coordinate to be `o(1)` scaled,
mass `o(1)` since the cont density at `0⁺` is the finite value
`e^{-τ}`. This is the only place profile density enters; owner
counting alone was killed in PR #24 §1. Hence, with
`deficit(q,t) := #{l+r' > t : l ∈ L_q, r' ∈ R_q'}`
`- |Δ(L₀) ∩ (t,S_q]| - |Δ(R₀') ∩ (t,S_q]|`:

**`B ≥ deficit(q,t) - o(w²)` for every `q ∈ [1/2,1]`, `t ≤ S_q`.**
[proved-written] So a uniform finite inequality
`deficit(q,t) ≥ c m²` at some scale/threshold (Sidon atom clusters,
size `m`) gives alignment deficit
`T_L + T_R ≤ (1 - cα² + o(1))w²`, `B ≥ (cα² + o(1))w²` in `𝒫`.
No such `c` is claimed proved; see §5.

## 3. Single-scale pricing kills [killed]

- **Median threshold** [killed]: at `t = T = a + a'` (median sum),
  distribution `X = Y =` mass `1/2` at `a`, mass `1/2` uniform on
  `[a, L]`, `L → ∞`, gives `P(X+Y > T) = 3/4`,
  `P(X-X' > T) = P(Y-Y' > T) = 3/8`, tail deficit `D(T) = 0`.
  No single threshold at median scale prices alignment.
- **Full-cluster integral ratio** [killed]: `∫₀^∞ D(t)dt =
  ∫(1-F_X)² + ∫(1-F_Y)²` [proved-written, CDF identity], but for
  concentrated-plus-outlier atom sub-profile (mass `1-ε` in width
  `x ≍ m²`, mass `ε` at `D ≫ x`) the ratio to width `D` tends to
  `0` as `D/x → ∞`. Full-cluster (`q = 1`) averaging alone cannot
  give uniform `c`; subcluster scales are necessary.
- **Shell integer bound** [killed]: `|Δ(L) ∩ (t,S]| ≤ S - t` is too
  weak: sum injectivity forces `S_q ≥ (qm)²/2 - O(1)`, so
  `tail - 2(S_q - t)` is negative at the relevant thresholds.
  Shell capacity must be bounded by difference-set structure
  (budget, §1), not interval length.
- **Distribution-only pair-count pricing** [killed,
  exact-computation §4]: `k` congruent geometric clusters (equal
  mass, locations ratio `8`) have max pair-count shell deficit
  coefficient decaying `0.58, 0.48, 0.40, 0.29, 0.22` for
  `k = 2,3,4,6,8` (`~2/k`): no uniform `c` from sub-profile
  distribution + pair counts alone. The family is **not Sidon**
  (congruent clusters repeat differences, violating §1 budget), so
  this kills distribution-only arguments, not the alignment
  deficit itself. Sidon difference-disjointness is essential.

## 4. Exact computation [exact-computation]

`research/align-deficit/shell_deficit.py` (+ `results.json`),
replayable. For actual Sidon clusters `L₀ = R₀' = S`, max over
`q ∈ [1/2,1]`, `t` of `deficit(q,t)/m²` (distinct-difference shell):

| family | m | width | max deficit coeff |
|---|---|---|---|
| Bose–Chowla p=31 | 31 | 914 | 0.732 |
| Bose–Chowla p=61 | 61 | 3674 | 0.732 |
| Bose–Chowla p=101 | 101 | 10113 | 0.682 |
| Bose–Chowla p=199 | 199 | 39340 | 0.659 |
| greedy Sidon | 30 | 1311 | 0.279 |
| greedy Sidon | 50 | 4850 | 0.252 |
| greedy Sidon | 80 | 15687 | 0.267 |

Argmax at `q = 1`, `t ≈ 0.65·width` in all tested Sidon families:
sums are stochastically larger than differences, and Sidon
distinctness prevents shell capacity from being refilled by
repeated differences. Contrast §3 multi-scale distribution family
(pair-count shell, not Sidon): coefficient `→ 0` like `2/k`.
Evidence only; no uniform `c` claimed from computation.

## 5. Residual / next flip lemma [open, exact]

> **Update (Dec 11, cook front 6): scale-selection as stated below is
> FALSE.** Digit-separated geometric Sidon family
> `i + B·i² + B²·3^i` (`B = 4m²+1`) has shell deficit `≤ 9m` at every
> scale/threshold [Lean, `research/align-falsifier/`]. A width
> hypothesis `D ≤ W·m²` with `c = c(W) = O(1/log W)`, or coexistence
> pricing of a spread atom inside `𝒫`, is essential. See
> `research/align-falsifier/ALIGN-FALSIFIER.md`.

**Scale-selection lemma.** Prove `∃c > 0` such that for all Sidon
`L₀, R₀' ⊂ [0,∞)` of size `m` (atom clusters; no width hypothesis
beyond finiteness), `∃q ∈ [1/2,1]`, `t ≤ S_q` with
`deficit(q,t) ≥ c m²`. Candidate `c = 1/32` [conjectured, evidence
§4]. Proof must use difference budget (§1) across dyadic location
shells: shell capacities at dyadic scales are disjoint difference
sets, so `Σ_shells shell_capacity ≤ m²`; a distribution with small
deficit at every scale must spend difference budget at every scale,
contradicting Sidon disjointness once subcluster tails are summed
against the budget. Formalising that summation (tails vs budget
across scales, asymmetric ends) is the flip.

Consequences if proved [proved-written §2]: alignment deficit
`T_L + T_R ≤ (1-δ)w²`, `B = Θ(w²)` in `𝒫`, closing the internal
horn of C-ALIGN. **Not** a #30 coefficient: bulk-owner location
pricing (`B = Θ(w²)` short bulk pairs vs `v_N - budget ≥ δ`) remains
the second horn, equivalent to OT/ML-OWN by C-WRAP + quadrant
additivity [input]. Container-dispensed check: constraint yes
(C-ALIGN-SHELL defined from `A` itself, no kernel/cover scaffold),
proof no (scale selection open; model-B container also not
dispensed, ML-DUAL open, best exact `9ab - 8 = +4.38e-5` [input]).
No `δ/ε`/coefficient for #30 claimed. No Palomar/upstream/external/
new repos. Draft PR stacked on PR #20 via PR #24 branch; do not merge
as certified landing (Lean not in lake targets).

## 6. Bridge intersections (arXiv × MSC)

math.NT (11B75 Sidon sets, 11N37 additive number theory) × math.CO
(sumset/difference-set alignment, shell scale selection) × math.PR
(renewal profile, atom/cont density) × math.CA (boxcar variance
`v_N`, quadrant identity) × math.OC (adversarial constraint loop,
scale/threshold optimisation) × 68V15 (Lean certification of finite
core). Bridges: NT×CO = difference budget vs sum tail; NT×PR =
atom sub-profile freedom vs Sidon anti-concentration; CO×OC =
dyadic scale selection as optimisation over `(q,t)`; PR×OC =
bulk-owner location pricing against profile density (open horn);
CA×NT = `v_N` budget vs present density (C-WRAP input).
