# CHO record bound — scope (Erdős 30, `carter_hunter_obryant`)

**Target:** formal-conjectures variant `erdos_30.variants.carter_hunter_obryant` —
`∃ C : ℝ, ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + (0.98183 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C`,
where `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)`. Currently a `sorry` in
formal-conjectures with **no formal proof anywhere**.

**Context:** the `erdos_turan` half (C = 2, from Lindström) is already proved and
certified in this repo (main `380b1aa`, 0 sorry, CI green). This document scopes
ONLY the CHO half, for a later one-entry bundle (`erdos_turan` + CHO) on Palomar.
A single Palomar entry can list several theorems (cf. entry 000061 listing five
problems, 000049 listing two), so the bundle shape is structurally fine — the
repo would need both theorems proved under one version with the comparator
covering both.

**Paper:** Carter, Hunter, O'Bryant, "On the Diameter of Finite Sidon Sets",
arXiv:2310.20032, Acta Math. Hungar. 175 (2025), 108–126.

## ⚠️ Correction to the brief: the hand-verifiable coefficient is 0.99529, not 0.99058

Thm 2.1 gives `b ≤ 1.99058`, and by Prop 1.3 the `h(N)` coefficient is `b/2 =
1.99058/2 = 0.99529` (0.99058 would need `b = 1.98116`). It still beats
O'Bryant's 0.99703, but only by 0.00174. The full route is as briefed:
`1.96365/2 = 0.981825 ≈ 0.98183`. This correction applies to the memory note
that said "0.99058" — fix it there, not just here.

## Verdict (one line)

**Attack the hand-verifiable §2 route first (coefficient 0.99529, a genuine new
record, no computer) — it does NOT close the fc CHO variant, which demands
0.98183 exactly. The full 0.98183 is attackable only after a verified-LP
pipeline is built, and that pipeline is likely bigger than the rest of the
formalization combined. Do not start §3.2 before ETSSE + §2 + Lemmas 3.1/3.2
exist.**

## 1. The exact target, and the diameter ↔ h(N) conversion

**Paper target** (Abstract, §1): a `k`-element Sidon set has
`diam ≥ k² − b·k^{3/2} − O(k)` with `b ≤ 1.96365`; "equivalently" a Sidon set
of diameter `n` has at most `n^{1/2} + 0.98183·n^{1/4} + O(1)` elements.

**Conversion — Prop 1.3 (§1.1):** `R(n) ≤ n^{1/2} + (c/2)·n^{1/4} + O(1)` iff
`diam(𝒜) ≥ k² − c·k^{3/2} − O(k)` for all `k`-element Sidon `𝒜`. The paper
calls it "a simple calculation" and gives no proof. The `c/2` is the whole
story: **0.98183 is `b/2`**.

Algebra, backwards (for the Lean inversion): let `k = h(N)`, `𝒜` attaining it,
so `diam(𝒜) ≤ N−1`. The diameter bound gives `k² − b·k^{3/2} − O(k) ≤ N`.
Write `k = √N + x`. Then `k² = N + 2x√N + x²` and
`k^{3/2} = N^{3/4} + (3/2)x·N^{1/4} + O(√N)` (for `x = O(N^{1/4})`).
Substituting: `2x√N ≤ b·N^{3/4} + O(√N)`, so `x ≤ (b/2)·N^{1/4} + O(1)`.
The `3/2`-term feeds only the `O(1)` constant `C`, so the coefficient `b/2`
is preserved exactly. In Lean this must be a **finitary** inversion, not
asymptotics: assume the diameter bound in explicit form
`diam ≥ k² − b·k^{3/2} − C₁k − C₂`, suppose
`k > √N + (b/2)·N^{1/4} + C`, derive `diam > N−1`, contradiction. That needs
rigorous real-power bounds of the form `(1+t)^{3/2} ≤ 1 + (3/2)t + O(t²)` — a
self-contained `Real.rpow` lemma, moderate cost, high leverage (it closes the
final step for *both* routes).

Slack discipline: `1.96365/2 = 0.981825`, so fc's 0.98183 exceeds it by only
`5×10⁻⁶` (worst LP value 1.963645 gives `7.5×10⁻⁶`). Any crude estimate that
loses coefficient is unaffordable; only `O(1)`-level losses are allowed.

**What the Lean proof never needs:** `b_∞ := limsup_k (k² − diam(𝒜_k))/k^{3/2}`
(§1, over minimum-diameter sets) and `Filter.limsup`. Thms 2.1/3.3 are stated
for *all* `𝒜`, so the finitary diameter bound + inversion suffices; `b_∞` is
only packaging.

**Typo flag:** ar5iv's Thm 3.3 statement reads `diam(𝒜) ≤ k² − …` — the `≤`
must be `≥` (abstract, Thm 2.1, and §1 all say "at least"). Verify against the
PDF before pinning any Lean statement direction.

## 2. Proof skeleton, backwards, in dependency order

### Stage 0 — Setup (shared by everything)

0. **Translation invariance.** WLOG `min 𝒜 = 0` (paper does this explicitly in
   the §4 proof of Thm 4.1). Sidon-ness, diameter, and all window counts are
   shift-invariant. In Lean: a shift lemma for `IsSidon` + `Finset.image (·+c)`,
   or carry `min` everywhere (much worse). Do this first.
1. **Window counts.** For `T ∈ ℕ`, `Aᵢ⁽ᵀ⁾ := |𝒜 ∩ [i−T, i)|` (Thm 1.1). In
   Lean: `((Finset.Ico (i-T) i).filter (· ∈ A)).card`, as a function `ℤ → ℕ`
   or `ℕ → ℕ` with truncation care. **This definition does not exist anywhere
   in fc/Mathlib — it is the first new definition.**
2. **End-monotonicity of window counts.** On `i ∈ [min 𝒜, min 𝒜 + T]` the window
   only gains elements, so `Aᵢ⁽ᵀ⁾` is nondecreasing; symmetrically nonincreasing
   near the right end. Elementary `Finset.card` monotonicity, but it underpins
   every hitting-time argument below. Also the window-difference identity:
   `#𝒜` in an interval `= A⁽ᵀ⁾_b − A⁽ᵀ⁾_a` for suitable endpoints — used
   constantly in §2/§3.

### Stage 1 — The Erdős–Turán Sidon Set Equality (ETSSE), Thm 1.1 (§1.1) — THE keystone

```
diam(𝒜) = |𝒜|²T² / (T(T+|𝒜|−1) − (2S+V)) − T
```

where `S(𝒜,T) = Σ_{r=1, r∉𝒜−𝒜}^{T−1}(T−r)` and
`V(𝒜,T) = Σ_{i=min+1}^{T+max} (Aᵢ⁽ᵀ⁾ − |𝒜|T/(T+diam))²`.

**Crucial: the paper does NOT prove Thm 1.1** — it is imported from O'Bryant
2022. So in Lean it must be proved from scratch, in three sub-lemmas:

- **(1a) Variance identity** (pure sums, no Sidon):
  `Σᵢ C(Aᵢ,2) = ½·k²T²/(a_k+T) − ½kT + ½V`. Sketched in the §4 proof of
  Thm 4.1: `Σᵢ Aᵢ = kT`, expand `V` as `Σ Aᵢ² − (Σ Aᵢ)²/(range)`. Routine
  `Finset.sum` algebra + `Real` field manipulations, with a large index range
  and rational mean `Ā = kT/(T+diam)`. Moderate.
- **(1b) Difference-count identity** (this is where Sidon enters):
  `Σᵢ C(Aᵢ,2) = Σ_r s_r(T−r)` where `s_r` = # pairs with difference `r`;
  Sidon ⇒ `s_r ≤ 1` for `r ≠ 0`, so the sum is `C(T,2) − S`. Double counting
  over pairs `(x,y)` and indices `i`. fc's proved lemmas
  `erdos_turan_counting` / `elementary_difference_count` / `distinct_sums_card`
  plausibly cover part of this — their exact statements were not re-verified
  against fc `30.lean` this session; read them before relying on them. Even
  so, the *equality with the `S`-deficit* in ETSSE form is new.
- **(1c) Solve for diameter:** equate (1a) and (1b), rearrange the rational
  equation to isolate `diam`. Pure algebra, but the denominator must be shown
  positive/nonzero (needs a crude diameter lower bound — Lindström, already
  available — to keep `T(T+k−1) − (2S+V) > 0`).

**Then Cor 1.2 (§1.1):** if `V(𝒜, ⌈τk^{3/2}⌉) ≥ v·k^{5/2} − O(k²)` then
`b_∞ ≤ τ + 1/τ − v/τ²`. Proof: plug `T = τk^{3/2} + O(1)` into ETSSE, expand
the fraction. **In Lean, restate finitarily** (no `b_∞`, no `O`): an explicit
lemma "if `V ≥ v·k^{5/2} − Ck²` and `τk^{3/2} ≤ T < τk^{3/2}+1`, then
`diam ≥ k² − (τ + 1/τ − v/τ²)·k^{3/2} − C′k`". Fiddly real inequalities,
division estimates, `Nat.ceil` bounds. It is the *only* place ETSSE is used:
every later lemma ends by invoking Cor 1.2. Note the paper dismisses `S`
entirely (`S ≥ 0` trivial) — good news for Lean: `S` needs only its
definition and nonnegativity.

**Bootstrap dependency:** Cor 1.2's proof uses `Ā ~ τk^{1/2}`, i.e.
`diam ~ k²`, which needs the *old* bound `diam ≥ k² − 2k^{3/2} − O(k)` —
i.e. Lindström, already proved in this repo's `Erdos30.lean`
(`sidon_card_le_lindstrom`). So Stage 1 leans on the existing Lindström file
for explicit two-sided control of `Ā = kT/(T+diam)`.

### Stage 2 — The hand-verifiable bound, Thm 2.1 (§2): `b ≤ 1.99058` (coefficient 0.99529)

Two windows, two levels. Fix `τ > 0`, `T = ⌈τk^{3/2}⌉`, `Ā = kT/(T+diam)`.

- **(2a) Cutoffs.** Levels `0 < α₁ < 1 < α₂`. `uⱼ` = first `i ∈ [min, min+T]`
  (scaled by `T`) with `Aᵢ⁽ᵀ⁾ ≥ αⱼĀ` (or 1 if none); `vⱼ` analogously from
  the right end; `wⱼ = uⱼ + vⱼ ∈ [0,2]`. Needs Stage-0 monotonicity so "first
  hitting time" partitions the end intervals into regions where `Aᵢ⁽ᵀ⁾` is
  uniformly below `α₁Ā` / above `α₂Ā`.
- **(2b) Bound (1)** (eq. (1)): restrict the `V`-sum to the four end intervals,
  lower-bound `(Aᵢ−Ā)² ≥ (αⱼ−1)²Ā²` there, get
  `V ≥ (w₁(α₁−1)² + (2−w₂)(α₂−1)²)·τ³k^{5/2} − O(k²)`, hence via Cor 1.2:
  `b ≤ τ + 1/τ − τ(w₁(α₁−1)² + (2−w₂)(α₂−1)²)`. Straightforward sum-splitting
  + the `Ā² = τ²k + O(k^{1/2})` estimate. The `O(k²)` error terms must be made
  explicit (ceil/floor losses, `Ā` vs `τk^{1/2}`) — the main grind here, but
  local and checkable.
- **(2c) Bound (2)** (eq. (2)): second window `T′ = ⌈cT⌉`, `0 < c < 1`. Key
  idea: if `A⁽ᵀ⁾` rockets to `α₁Ā` fast then stays below `α₂Ā` (i.e. `u₂−u₁`
  large), the interval `[min+u₁T, min+u₂T)` has low density
  (`≤ (α₂−α₁)Ā` elements), so `Aᵢ⁽ᵀ′⁾` is far below `Ā′ = cĀ + O(1)` for
  many `i`. Yields `V(T′) ≥ […]·τ³k^{5/2} − O(k²)` and via Cor 1.2 with
  `τ ↦ cτ`:
  `b ≤ cτ + 1/(cτ) − (τ/c²)((w₂−w₁−2c)(c−(α₂−α₁))₊² + w₁(c−α₁)₊²)`.
  Hardest lemma of §2: interval-counting with explicit endpoints, `(x)₊ =
  max(0,x)` case splits, two-sided window estimates.
- **(2d) Parameter plug + linear finish:** `τ = 1.07950`, `α₁ = 0.72720`,
  `α₂ = 1.31609`, `c = 0.86838`. Then (1) becomes
  `b ≤ 1.7901428 − 0.0803363·w₁ + 0.1078559·w₂` and (2) becomes
  `b ≤ 3.3009719 + 0.7181409·w₁ − 0.7466741·w₂` (coefficients rounded in the
  weakening direction — paper says so explicitly). Final step: if
  `1.5108291 + 0.7984772·w₁ − 0.8545300·w₂ ≥ 0` then bound (1) is `≤ 1.99058`,
  else bound (2) is. Pure linear arithmetic in `w₁, w₂` — `linarith`-scale
  *once the coefficient inequalities are verified by `norm_num`* (rational
  arithmetic in the parameters; no square roots). This final step is genuinely
  hand-checkable in Lean.

### Stage 3 — Generalization, §3: Lemmas 3.1, 3.2, §3.2 cells, Thm 3.3 (`b ≤ 1.96365`)

- **(3a) Symmetrization (§3.1):** `Bᵢ⁽ᵀ⁾ := ½(A_{min+i}⁽ᵀ⁾ + A_{max+T+1−i}⁽ᵀ⁾)`
  — average of the two ends. Key inequality
  `(x−z)² + (y−z)² ≥ 2((x+y)/2 − z)²` lets the `V`-sum over both ends be bounded
  by `2Σ(Bᵢ−Ā)²`. Needs `Bᵢ` monotone on `[min, min+T]`. `Bᵢ` is
  half-integer-valued; work in `ℝ`.
- **(3b) Lemma 3.1:** `K` levels `0 < α₁ < … < α_K`, cutoffs `wⱼ ∈ [0,1]`
  (first hitting times of `Bᵢ`; `w₀ = 0`, `w_{K+1} = 1`, `α₀ = 0`,
  `α_{K+1} = ∞`). Partition `[min+1, min+T]` into
  `Wⱼ = [min+wⱼT+1, min+w_{j+1}T]`. On `Wⱼ`,
  `|Bᵢ−Ā| ≥ Ā·min_{z∈[αⱼ,α_{j+1}]}|z−1| − O(1)`. Gives
  `b ≤ τ + 1/τ − 2τ·Σ_{j=0}^{K}(w_{j+1}−wⱼ)·min_{[αⱼ,α_{j+1}]}(z−1)²`. The `min`
  is explicit per interval (0 if it straddles 1, else an endpoint square).
  Generalizes (2b); moderate extension once Stage-2 machinery exists.
- **(3c) Lemma 3.2:** the second-window bound, generalized. For each `i`,
  `xᵢ` = smallest `j` with `min+wⱼT+1 ≥ i−T′`, `yᵢ` = largest `j` with
  `min+wⱼT < i`. Window `[i−T′, i)` lies inside `I = W_{xᵢ−1} ∪ … ∪ W_{yᵢ}`
  (upper count) and contains `W_{xᵢ} ∪ … ∪ W_{yᵢ−1}` (lower count), giving
  the combined estimate (5). Then `qⱼ, rⱼ, p, ζ, η` package the finitely-many
  changes of `xᵢ, yᵢ` as `i` varies, yielding the `b`-bound as a sum over
  `L` pieces with piecewise-constant `(xᵢ, yᵢ)`. **Hardest combinatorial lemma
  in the paper**: interval-containment counting with mirrors, endpoint
  bookkeeping, and a finite partition of the `i`-range. In Lean this is a
  large definition + bookkeeping effort; the `p/ζ/η` packaging is essentially
  a small combinatorial API to build.
- **(3d) Cells (§3.2.1):** `qⱼ = wⱼ + c`, `rⱼ = wⱼ` (since `xᵢ` changes when
  `i−T′ = min+wⱼT`, i.e. `i = min+(wⱼ+c)T`). A cell = an interlacing pattern
  `s = (s₀,…,s_{K+1})` of `q` vs `r`; cells are convex polytopes cut out by
  affine inequalities `wⱼ + c ≶ w_{j′}`. On a cell, `ζ, η` (hence the Lemma 3.2
  bound) are affine in `w`. Nonempty cells must satisfy `sⱼ ≥ j` and `s`
  weakly increasing, plus `c`-dependent constraints.
- **(3e) LP combination (§3.2.2) + Thm 3.3:** for each cell, two LP cases
  (Lemma 3.1 bound larger vs Lemma 3.2 bound larger); with multiple windows,
  one case per bound being largest over each nonempty cell-intersection.
  Parameters: `K = 6`, four windows, `τ = 1.12733`, `c₁ = 0.66461`,
  `c₂ = 0.67780`, `c₃ = 0.71884`,
  `α = (0.70749, 0.78822, 0.87175, 1.12464, 1.18020, 1.24610)`.
  **127 nonempty cells per Lemma 3.2 instance; 24,822 triples with nonempty
  intersection; 40,964 LP cases total**; worst
  `w ≈ (0.13398, 0.30015, 0.46220, 0.96476, 0.97795, 1)`, all four bounds
  equal 1.963645 there. Parameters are a local minimum — "nudging any of
  them by `10⁻⁵` leads to a worse bound".

### Stage 4 — Not needed

§4 (`g`-thin Sidon sets, Thm 4.1, `ε_g ≥ 1/(50g²)`) is irrelevant to the fc
variant (`g = 1` only). Skip entirely. Note the paper's own remark that
Lemmas 3.1/3.2 never use Sidon-ness for the `V`-bound — only ETSSE does —
which is why the same `V`-machinery ports to §4; for us it means the
`V`-lemmas can be proved for *arbitrary* finite sets of integers, with Sidon
entering only via ETSSE.

## 3. What exists vs what must be built

**Exists:**
- fc `FormalConjecturesForMathlib/Combinatorics/Basic.lean`: `IsSidon`,
  `Finset.maxSidonSubsetCard`, `le_maxSidonSubsetCard_iff` (attainment — used
  to pass from a per-set diameter bound to `h(N)`).
- fc `30.lean`: `elementary_difference_count`, `distinct_sums_card`,
  `erdos_turan_counting`, `lindstrom_weak` **proved**; `erdos_turan`,
  `lindstrom`, `singer`, `balogh_furedi_roy`, `obryant`,
  `carter_hunter_obryant` still sorry (Dec 8 verification; the exact
  statements of the four proved lemmas — and how much of ETSSE step (1b) they
  cover — were not re-verified this session; read them before relying on them).
- This repo: `Erdos30.lean` proves `sidon_card_le_lindstrom` + `lindstrom`
  (`h(N) ≤ √N + N^{1/4} + 1`) via step-`r` differences + telescoping. This is
  the bootstrap for Stage 1 (crude diameter bound) and the template for the
  counting style (ordered enumeration via `Finset.orderEmbOfFin`,
  `Finset.sum_bij`, telescoping).
- nyapi's repo (see §4): the window-variance core, shift/assembly pattern,
  real-number infrastructure.
- Mathlib (rc2, this repo's pin): no Sidon API in Mathlib v4.35.0-rc2 (Dec 8
  grep). The needed surface already works in this repo (`Finset.card`/`sum`/
  `Ico`/`orderEmbOfFin`, `Real.sqrt`/`Real.rpow`, `Filter.eventually_atTop`).
  Everything CHO-specific (`Aᵢ⁽ᵀ⁾`, `S`, `V`, `Bᵢ`, cutoffs, cells) is
  certainly absent. Do not assume any other Mathlib lemma exists without a
  file-path check.

**Must be built (new):** `Aᵢ⁽ᵀ⁾`, `S`, `V`, `Bᵢ` definitions;
translation-invariance + end-monotonicity API; ETSSE (1a)+(1b)+(1c); finitary
Cor 1.2; finitary Prop 1.3 inversion; §2 cutoff/bound machinery; §3 Lemma
3.1/3.2 + `p/ζ/η` API; §3.2 cell enumeration + LP certification (see §5).

## 4. Reusable machinery: nyapi's BFR/O'Bryant repo (firsthand)

**Repo:** https://github.com/nyapicom/erdos30-sidon-bounds, commit
`6b66ea7f3c0855630aef6782dd02c605433600ea` (HEAD of `main`, 2026-12-02 — exactly
the commit pinned in the Palomar record for entry PALOMAR-2026-12-03-000049).
Only 3 commits, all Dec 2, 2026. Licence Apache-2.0 (reuse permitted with
attribution; preserve copyright/licence notices if copying code).
**Toolchain: Lean v4.36.0 / Mathlib v4.36.0 — a mismatch with this repo's rc2
(v4.35.0-rc2) pin.** Reuse likely needs porting or a toolchain decision by Sven.
**Authorship:** "Written by Claude Opus 5.5 (Anthropic), as an agent in Claude
Code… maintained by nyapicom." Review status self-assessed, no human review
("No human has reviewed the proof mathematically; Lean's kernel checks it").
**Sorry/axioms:** the only `sorry`/`admit`/`axiom` hits are the two `sorry`s in
`Challenge.lean` (statement placeholders, by design). Palomar record: kernel-
checked by Lean + independent kernels nanoda and con-ron, permitted axioms
exactly `[propext, Quot.sound, Classical.choice]`, `sorry_count: 0`. (No build
was run this session; the sorry-free claim rests on textual grep + the Palomar
verification record, not on own elaboration.)

**File inventory (1,187 Lean lines):** `Challenge.lean` (52, statements +
`IsSidon`/`h` definitions), `Solution.lean` (64, both theorems proved,
threshold `N ≥ 10^40 + 1`), `Erdos30Sidon.lean` (4, re-export),
`Erdos30Sidon/Basic.lean` (30), `Erdos30Sidon/Bounds.lean` (1,037 — the whole
development).

**Exact statements (namespace `Erdos30Sidon`):** per-set bounds
`sidon_card_le_obryant` / `sidon_card_le_bfr` for `A ⊆ range (N+1)` with
`10^40 ≤ N`. **BFR is a corollary of O'Bryant in this repo**
(`sidon_card_le_bfr` is `sidon_card_le_obryant.trans` + `gcongr`/`norm_num`),
and the O'Bryant constant is reached **by the BFR method with tighter real
estimates, not by O'Bryant's own proof** (per `formalization.yaml`).
**Byte-identical to fc? No — equivalent by proof, not by text.** fc defines
`h` as `Finset.maxSidonSubsetCard (Finset.Icc 1 N)` and uses its own (generic)
`IsSidon`; nyapi spells both out specialised to `ℕ` (powerset-filter-sup for
`h`). `formalization.yaml` claims the equivalence was checked in Lean
(`IsSidon` agrees by `Iff.rfl`, `h N = Erdos30.h N` proved) — **but no such
equivalence proof file exists in the repo, so that claim is unverified
firsthand.** Any reuse must re-establish the equivalence to fc's API itself.

**Proof structure (`Bounds.lean`):** Layer 1 — Erdős–Turán window counting
(`sidonWindow`, `sum_card_sidonWindow`, `sum_offDiag_sidonWindow`,
`sidon_window_bound` via Cauchy–Schwarz, Lindström `k ≤ √N + N^{1/4} + 1`);
Layer 2 — BFR variance + Lindström-with-slack (`sum_sq_card_sidonWindow`,
`sum_sq_card_sidonWindow_sub_le`, `sidon_window_blocks` with four end blocks,
`orderPairs` machinery, `sidon_lindstrom_slack`); Layer 3 — real-number step
(`bfr_real_*` lemmas, contradiction via `nlinarith`, constants with slack down
to ≈0.9965, `N ≥ 10⁴⁰` so `x ≥ 10¹⁰`).

### Carries over directly
- **The window-variance core is the same object.** CHO's
  `V(A,T) = Σ (Aᵢ⁽ᵀ⁾ − Ā)²` is nyapi's `Σ_t (|W t| − c)²` (indexing/centering
  aside). Directly reusable: `sidonWindow`, `sum_card_sidonWindow`,
  `sum_offDiag_sidonWindow`, `sum_sq_card_sidonWindow`, and especially
  `sum_sq_card_sidonWindow_sub_le` (variance bound for arbitrary centre `c`
  and window set `T`) — CHO needs this applied at several window sizes with
  different centres `Ā`, `Ā′`.
- **`isSidon_image_sub` / `exists_sidon_shift` / the `Solution.lean` assembly
  pattern** (attain `h N`, shift to `{0,…,N−1}`, apply per-set bound, monotone
  passage `N−1 → N`) — reusable almost verbatim, modulo the `+C` in the CHO
  statement.
- **Erdős–Turán + Lindström as seed bounds** (`sidon_card_le_sqrt_add` /
  `sidon_card_le_sqrt_add_rpow_add_one`): the trivial `b_∞ ≤ 2` baseline and
  the `k ≤ x² + 5x` a-priori bound that the real step uses (CHO needs the same
  kind of crude bound to control error terms).
- **Real-number infrastructure**: `x = N^{1/4}`, `x⁴ = N`, `√N = x²` via
  `Real.rpow_inv_natCast_pow`, `⌈x³⌉₊`/`⌊·⌋₊` window parameters with
  `Nat.le_ceil`/`Nat.ceil_lt_add_one`/`Nat.floor_le` bounds, and the
  `nlinarith`-driven real-estimate style.
- **Enumeration/prefix machinery** (`exists_strictMono_enum`,
  `lt_card_filter_iff`, etc.) — reusable if the CHO formalization counts
  elements in intervals through an enumeration; likely needed for the
  level-cutoff definitions.

### Needs generalisation
- **One window → a family of windows.** Nyapi fixes a single `m ≈ x³`
  (implicitly `τ = 1`) and one level `c = x`; CHO needs `T = ⌈τk^{3/2}⌉` plus
  several `T′ⱼ = ⌈cⱼT⌉`, each with its own centre. The variance lemma must be
  re-applied per window, and the end-block lemma `sidon_window_blocks` (fixed
  `β = 1/25`, single level, four blocks) must become the **level-crossing
  cutoff** machinery: first hitting times `uⱼ, vⱼ` (or symmetrised `wⱼ`) where
  window counts cross levels `αⱼ·Ā`, for `K` levels.
- **Symmetrisation.** CHO §3 averages the two ends:
  `Bᵢ⁽ᵀ⁾ = (Aᵢ⁽ᵀ⁾ + mirror)/2`, using
  `(x−z)² + (y−z)² ≥ 2((x+y)/2 − z)²`. Nyapi keeps four separate end blocks;
  the symmetrised form is a (small) new definition + inequality.
- **Lindström difference-counting is dropped, not reused.** CHO dismisses `S`
  with the trivial bound `S ≥ 0` and works purely with `V`. Nyapi's whole
  `orderPairs`/`lindstrom_slack` layer (the BFR ingredient that plays
  Lindström against Erdős–Turán) has **no counterpart in CHO** — dead weight
  for CHO, except as a source of Finset-summation techniques.
- **Real step must be rebuilt, not re-parameterised.** Nyapi's `bfr_real_*`
  lemmas are tuned to fixed constants (`β = 1/25`, `λ = 17/20`, target
  `0.99703`) with `x ≥ 10¹⁰` and exact `N ≥ 10⁴⁰`. CHO's real step is a family
  of affine-in-`w` bounds (Lemmas 3.1/3.2) whose coefficients depend on the
  parameters `(τ, α, c)` — a different, parameterised shape.

### Missing entirely (not in nyapi)
- **The ETSSE identity (Thm 1.1) and Corollary 1.2.** The exact equality and
  the reduction `b_∞ ≤ τ + 1/τ − v/τ²` do not exist in nyapi (direct
  contradiction argument instead). This is the new foundation lemma for CHO,
  plus Prop 1.3 (diameter ↔ `R(n)` conversion) to land the fc statement.
- **Multi-level / multi-window framework:** Lemma 3.1, Lemma 3.2, and the
  §3.2.1 cell decomposition.
- **The computer-assisted certification** (see §5).
- **`O(1)` / `O(k)` bookkeeping.** Nyapi proves clean no-constant bounds for
  `N ≥ 10⁴⁰`; CHO's statement has `∃ C` and the diameter form has `−O(k)`
  remainders, with `O(k²)` errors in every `V` bound. The asymptotic
  error-term algebra is pervasive new work.

## 5. The computer-assisted part — verdict: NOT a checked computation; a verified-LP project

**The certificate is not a data file of checkable inequalities. It is a
procedure: enumerate a case split, solve ~41,000 small linear programs in
floating point, take the worst case.**

- **The mathematics it feeds:** §3 generalises the §2 two-window argument:
  Lemma 3.1 (one bound from the main window `T`, affine in the cutoff vector
  `w`) and Lemma 3.2 (one bound per extra window `T′ = ⌈cT⌉`, **piecewise**
  affine in `w`). The pieces ("cells") are convex polytopes cut out by
  orderings of `wⱼ` vs `wⱼ + c`; on each cell the Lemma 3.2 bound is a single
  affine function ("cell function"). Combining the bounds (§3.2.2): for each
  cell, split into two cases (which bound is larger); each case is one LP
  (affine objective + affine constraints). With several windows, one case per
  combination of cells × which bound is largest.
- **The certificate, exactly (Thm 3.3, §3.2):** `K = 6` levels, four windows
  total — one Lemma 3.1 instance + three Lemma 3.2 instances — with
  `τ = 1.12733`, `c₁ = 0.66461`, `c₂ = 0.67780`, `c₃ = 0.71884`,
  `α = (0.70749, 0.78822, 0.87175, 1.12464, 1.18020, 1.24610)`.
  **127 nonempty cells per Lemma 3.2 instance; 24,822 triples of cells with
  nonempty intersection; 40,964 LP cases in total** (after discarding
  infeasible ones); worst-case
  `w ≈ (0.13398, 0.30015, 0.46220, 0.96476, 0.97795, 1)`, where all four
  bounds are equal (up to rounding) to **1.963645** — i.e. only **5×10⁻⁶**
  below the claimed 1.96365.
- **Where the code/data lives:** no arXiv ancillary file. The paper (§3.2,
  proof of Thm 3.3) points to https://github.com/dcartermath/sidon (public, 2
  commits, head `a68392c`, single code file `verify.py` + README; Python
  3.11.6, NumPy 1.26.1, SciPy 1.11.3; "~2 minutes to run on a laptop").
  README states `verify.py` "implements the proof strategy described in
  Section 3 to verify Theorem 3.3" and "also automatically verifies Theorem
  2.1". **Language/tool: Python + SciPy LP solver (floating point).** The LPs
  are solved numerically; the paper publishes no exact-rational data, no LP
  dual certificates, and no per-case output. The "certificate" is the
  program's execution, not a checkable artifact. (The `verify.py` source
  itself was not read firsthand this session — only the repo landing page and
  the paper's description — so whether it emits any per-case data usable as
  dual certificates is unconfirmed from firsthand reading; the paper describes
  only floating-point SciPy LP solves, and no such output is mentioned
  anywhere.)
- **Feeds:** Theorem 3.3 (`b_∞ ≤ 1.96365`, i.e.
  `h(N) ≤ N^{1/2} + 0.98183·N^{1/4} + O(1)` via Prop. 1.3).

**Formalisation assessment — the full 0.98183 is formalizable in principle
(everything is finite) but the published certificate cannot be turned into a
Lean checked computation as it stands. Do not attempt it as the first target.**

1. **There is nothing small to `decide`.** The claim is "the maximum over
   40,964 LP optima is ≤ 1.96365." Each LP optimum is currently a
   floating-point number from SciPy. To make it exact you would need, for
   every one of the 40,964 cases, an **exact rational dual (Farkas)
   certificate** proving that LP's optimum is ≤ 1.96365. The published code
   does not emit these; producing them is new work — re-running the
   enumeration with an exact rational LP solver (or rationalizing SciPy's
   floating-point duals and re-verifying them exactly, with only 5×10⁻⁶ of
   margin at the worst case).
2. **Completeness of the case split is the hard part, and it is not data.**
   The 24,822 nonempty cell-triples and the 40,964 cases come from an
   enumeration (interlacing patterns `s`, feasibility tests). In Lean you must
   prove that *every* admissible `w ∈ [0,1]⁶` falls in some enumerated case
   and that no case was missed — i.e. prove the enumeration algorithm
   complete, or redo the combinatorics by hand. This is a proof about code,
   not a finite inequality check.
3. **Scale of kernel checking is untested.** Even with dual certificates in
   hand, that is ~41k rational-arithmetic verifications inside Lean. Whether
   `decide`/`norm_num`/`native_decide` on that volume is feasible (time,
   memory) is unknown — no Lean tactics were tested in this scoping, so no
   claim is made beyond flagging it as the open engineering question. A
   realistic design would be: prove one general verified LP-duality checker
   lemma, then apply it 41k times — but the per-case proof-term and
   elaboration cost is still unmeasured.
4. **The analytic core is independent work regardless.** ETSSE (Thm 1.1),
   Corollary 1.2, Lemmas 3.1/3.2, and the `O(k)`/limsup bookkeeping all need
   formalizing from scratch. The computation is only the last mile.

**Alternatives if the LP pipeline stalls:** (a) find a coarser, hand-verifiable
covering of the `w`-cube that still yields `b ≤ 1.96365` — no evidence in the
paper that one exists; (b) search for smaller-`K` parameters reaching 1.96365
with far fewer cells — the paper says larger `K` "almost certainly" improves
the bound and smaller-`K` experiments "suggest" 1.95 is reachable, but no
smaller parameter set is published, so this is itself a research/computation
task with uncertain payoff. The tightness (parameters a local minimum, `10⁻⁵`
nudges worsen it) means there is almost no room for sloppiness anywhere in §3.

## 6. The hand-verifiable route — §2, Theorem 2.1: the right first target

- **What it is:** §2 ("Using Two Windows"), Theorem 2.1:
  `diam(A) ≥ k² − 1.99058·k^{3/2} − O(k)`, i.e. **coefficient 0.99529** (see
  the correction at the top). Two window sizes only (`T` and `T′ = ⌈cT⌉`), two
  levels (`α₁, α₂`), parameters `τ = 1.07950`, `α₁ = 0.72720`,
  `α₂ = 1.31609`, `c = 0.86838`. The proof derives two affine bounds in
  `w₁, w₂ ∈ [0,2]` and closes with a one-line linear dichotomy. The six
  coefficients are explicitly rounded *in the weakening direction* to 7 digits,
  so truncation is harmless. The paper itself says the proof "will demonstrate
  most of the main ideas in the later computer-assisted bound."
- **Does it avoid the computer entirely?** Yes. No code, no LP, no case
  enumeration — the only numerics are the two affine bounds and the dichotomy,
  checkable by hand (and in Lean by `norm_num`/`linarith` on explicit decimals
  — untested, but these are two-line linear inequalities, not a computation).
- **De-risking value: high.** §2 builds exactly the infrastructure §3 reuses:
  ETSSE → Corollary 1.2 → window/variance lower bounds → conversion to `b_∞`
  (Prop. 1.3). Lemmas 3.1/3.2 are direct generalizations of the §2 argument
  (Lemma 3.1 with `K = 2` "exactly matches" the §2 first bound). Proving Thm
  2.1 first de-risks everything except the LP case-split — which is precisely
  the part whose formalizability is doubtful.
- **Explicit non-satisfaction of the fc statement:**
  `1.99058/2 = 0.99529 > 0.98183`. The 0.99529 variant does **NOT** satisfy
  `erdos_30.variants.carter_hunter_obryant`. The §2 route is therefore an
  **internal stepping stone only** — unless a separate fc variant for 0.99529
  were proposed and accepted upstream, which is a different decision requiring
  Sven's authorization, not something to assume. (A bundle of `erdos_turan` +
  a §2-0.99529 variant would be a *different* bundle from the one Sven asked
  about — it would need the new variant to exist first.)

## 7. Hou–Zhao — later lane only, NOT the submission target

**Claim (Thm 1.1, arXiv:2607.01169, v3, 4 Sep 2026):**
`F(N) ≤ N^{1/2} + γ₀·N^{1/4} + O(1)` with `γ₀ = 0.943492590… < 0.9435`,
improving CHO's 0.98183. Submitted 1 Jul 2026, current version v3.

**What it is:** §2, Lemma 2.1 (vector smoothing lemma) — the analytic core.
`R` symmetric probability kernels `p⁽ʳ⁾` on `m` bins, mixing weights `λ_r`,
boundary vectors `w⁽ʳ⁾` on `Lm` bins, subject to finite covering inequalities
(1) `Σ_r λ_r Σ_i p_i⁽ʳ⁾ w_{q+i}⁽ʳ⁾ ≥ 1` for `0 ≤ q ≤ Lm`. Then
`F(N) ≤ N^{1/2} + √(ab)·N^{1/4} + O(1)` with `a`, `b` explicit finite sums
(2)–(3). The proof is convolution/Cauchy–Schwarz, no computer. §3, finite
optimization: for fixed kernels/weights the boundary problem is a strictly
convex QP (Prop. 3.1, explicit primal–dual formulation). Numerical search
finds an 8-kernel floating-point candidate; **the optimizer is explicitly not
trusted** ("The numerical optimizer is not trusted by the proof", §3.2).
§4, Claim 4.1 — the exact certificate: `R = 8, m = 32, L = 4`; mixing weights
`λ = 10⁻⁸·(39490874, 8624912, 135342, 12911860, 20451562, 2832639, 9217142,
6335669)` (kernel 2 uniform); remaining kernels + all boundary vectors are
rational data in "the machine-readable certificate accompanying the paper";
kernel denominator `10¹²`, boundary entries denominator `10⁹` pre-correction,
common correction `η = 17/250000000000`. **The verifier checks all 129 covering
inequalities** (`q = 0…128`; `q = 128` is equality, least positive slack at
`q = 127` is `4735171805469436153/6250000000000000000000000000000`). `a` and `b`
are given as explicit rationals (13)–(14), and `ab < (9435/10000)²`. Verifier
SHA-256: `957a5afadd849ac4f97c2b71252abb5c796c2db3c91a608ab35097e3c49292a8`.

**Code/data:** GitHub https://github.com/HbZhao1/sidon-vector-smoothing
(verified firsthand: files `sidon_certificate_8kernel.py` — exact rational
verifier, Python 3.9+ stdlib only — plus `sidon_certificate.py` and
`sidon_numerical_search.py`, the exploratory NumPy/SciPy search). No arXiv
ancillary file is mentioned. This is a genuine finite exact certificate of the
kind CHO lacks: 129 rational inequalities + two rational constants + one
comparison.

**Why it is NOT the submission target:**
1. **Not peer-reviewed.** arXiv preprint only (July/Sep 2026); no journal, no
   refereeing. By contrast CHO is published in Acta Math. Hungar. (2025).
2. **Not an fc variant.** The fc Erdős 30 variants are `erdos_turan` (solved),
   `obryant` 0.99703 (solved), and `carter_hunter_obryant` 0.98183 (open,
   `sorry`). There is no 0.9435 variant. (Also: erdosproblems.com's problem
   page still lists 0.98183 as the current record; last edited 6 Apr 2026,
   before Hou–Zhao.)
3. **The load-bearing item is Lemma 2.1, not the certificate.** The 129
   inequalities are exactly checkable; the lemma's proof is new analytic work
   (weeks old, unrefereed) that would itself need formalizing and expert
   scrutiny before any submission could rest on it.

**Conditions for the later lane:** (a) peer review / journal publication of
Hou–Zhao (or independent expert vetting of Lemma 2.1); (b) an fc variant
statement for the 0.9435 constant (new variant, upstream decision); (c)
independent verification of their verifier and certificate data (re-running
`sidon_certificate_8kernel.py`, hash check against Claim 4.1) and a Lean
formalization of Lemma 2.1 + the 129-inequality check. Note the Hou–Zhao
framework itself looks far more Lean-friendly than CHO's: the finite part is
129 explicit rational inequalities, and the analytic lemma is a self-contained
convolution argument — the same shape as a normal formalization with a small
`decide`-able certificate (tactic performance still untested).
Adjacent context, **not firsthand-verified** (pointers only): Hou–Zhao's
introduction cites Tao et al.'s informal 0.97633 (AlphaEvolve-assisted,
blog-level). Search snippets of the erdosproblems.com #30 thread report
further forum-level improvements inside the Hou–Zhao framework (0.94325 with
a claimed Lean-checked covering check; 0.9428 via asymmetric kernels, with the
framework's limit claimed to be `2√2/3 ≈ 0.9428090`). Not read firsthand;
treat as pointers only.

## 8. Gap list ranked by leverage

1. **ETSSE (Thm 1.1) + finitary Cor 1.2.** Unblocks literally everything
   downstream; no `V`-bound can be converted to a diameter bound without it.
   Also the most self-contained large chunk (double counting + variance
   identity + rational solve).
2. **Finitary Prop 1.3 inversion + `(1+t)^{3/2}` rpow bounds.** Small, closes
   the final step for both routes, and fixes the exact target form (incl. the
   `5×10⁻⁶` slack discipline). Do early.
3. **Window-count API: `Aᵢ⁽ᵀ⁾`, end-monotonicity, interval-difference
   identities, `Ā` two-sided bounds (via Lindström).** Shared infrastructure
   for §2 and §3; without it no cutoff argument can even be stated.
4. **§2 bounds (1)+(2) + linear finish → Thm 2.1 (`b ≤ 1.99058`, coeff
   0.99529).** The first shippable new record; all of its machinery reuses
   in §3.
5. **Lemma 3.1 (symmetrized `Bᵢ`, `K` levels).** Generalizes §2 bound (1);
   moderate once (4) exists.
6. **Lemma 3.2 (`xᵢ, yᵢ, q, r, p, ζ, η`).** Hardest single combinatorial
   lemma; the §3 bottleneck before any LP question arises.
7. **§3.2 cell enumeration + LP certification → Thm 3.3 (`b ≤ 1.96365`).** The
   cliff. Dominates the whole project; must be solved as an engineering
   problem (certificate generation + verified checker), not as ordinary
   formalization.
8. **Numeric coefficient verification** (`norm_num` rational arithmetic for
   the parameter plugs in (2d) and Thm 3.3). Routine but exactness-critical at
   every stage.

## 9. Feasibility verdict + recommended order

- **§2 route (Thm 2.1, 0.99529): attackable.** A large but conventional
  formalization: definitions + monotonicity + two `V`-bounds + explicit
  `O`-tracking + a `linarith`-scale finish. No computer assistance, no
  enumeration, no LP. Estimated shape: several hundred lines on top of ETSSE,
  with the dominant cost being explicit error-term bookkeeping (every "~" and
  `O(k²)` in §2 must become an explicit constant) and the (2c) interval
  counting. It delivers a genuine new record (0.99529 < O'Bryant 0.99703) —
  **but it does NOT close fc's `carter_hunter_obryant`**, which demands
  0.98183 exactly. It would need a new fc variant or Sven's authorization to
  add one; flag that before starting.
- **§3 route (Thm 3.3, 0.98183): attackable only if the LP-certification
  problem is solved, and that problem is likely bigger than the rest of the
  formalization combined.** 40,964 LP cases cannot be hand-checked in Lean,
  and SciPy's floating-point optima are not certificates. The viable path is:
  rerun/extend the authors' code to emit per-case Farkas/dual certificates,
  then write a verified Lean checker that validates each certificate by
  rational arithmetic. That is a substantial standalone engineering project
  (certificate format, rational LP duality, efficient checking of ~41k cases
  — naive `norm_num` per case will not scale; needs a `decide`-friendly or
  kernel-efficient checker).
- **Recommended order:** (i) ETSSE + finitary Cor 1.2 + inversion (Stages 1 +
  §1-algebra) — this alone converts the project from "asymptotic sketch" to
  "finitary machine"; (ii) §2 to Thm 2.1, ship as a weaker-but-real record
  with a new fc variant if authorized; (iii) Lemma 3.1 + 3.2; (iv) only then
  attack the LP-certification pipeline for Thm 3.3, with the §2 result already
  banked. Do not start §3.2 before (i)–(iii) exist — the cell machinery is
  useless without Lemmas 3.1/3.2 feeding it.

## 10. Open questions / decisions needed (Sven's, not this scope's)

1. **The 0.99529 correction** — memory said 0.99058; it is 0.99529. Fix the
   record.
2. **fc variant for §2?** The §2 route needs a new fc variant (e.g. a
   `cho_hand` variant) or Sven's authorization to propose one upstream. The fc
   `carter_hunter_obryant` sorry can only be closed by §3.
3. **Toolchain for nyapi reuse:** nyapi is Lean v4.36.0; this repo pins rc2
   (v4.35.0-rc2), and 4.37 was rejected. Porting nyapi's `Bounds.lean` to rc2
   (or a toolchain decision) is a prerequisite for direct reuse.
4. **Bundle shape:** one Palomar entry with `erdos_turan` + CHO is
   structurally fine. The 380b1aa click HOLDS until CHO is scoped — it now is.
   Whether to submit `erdos_turan` alone now or hold for the bundle is Sven's
   call.
5. **LP pipeline go/no-go:** the Thm 3.3 certification is a standalone
   engineering project (dual-certificate generation + verified checker). Needs
   a go-ahead and an owner before (iv) starts.

## Sources (firsthand)

- Carter–Hunter–O'Bryant, arXiv:2310.20032, full ar5iv HTML (§§1–4 +
  references, 873 lines). Code repo https://github.com/dcartermath/sidon
  (landing page + README verified; `verify.py` source not read).
- nyapi repo https://github.com/nyapicom/erdos30-sidon-bounds @ `6b66ea7`
  (fresh clone; file inventory, exact statements, grep for sorry/axiom; no
  build run). Palomar entry PALOMAR-2026-12-03-000049 via search-indexed
  registry crawl (data API paths 404; entry page JS-rendered).
- Hou–Zhao, arXiv:2607.01169 v3 (4 Sep 2026), ar5iv full text; verifier repo
  https://github.com/HbZhao1/sidon-vector-smoothing (file list verified).
- fc `30.lean` variants confirmed via the rendered formal-conjectures docs
  site and the Dec 8 verification in this repo's `research/VERIFICATION.md`
  (the four proved lemmas' exact statements were not re-read this session).
- This repo: `Solution.lean` (34 lines, `erdos_turan` with C = 2),
  `Erdos30.lean` (426 lines, sorry-free Lindström), main `380b1aa`,
  toolchain `leanprover/lean4:v4.35.0-rc2`.

## Scoping method

Three parallel firsthand reads (paper skeleton; nyapi repo; computer-assisted
certificate + Hou–Zhao), synthesized here. No Lean was run and no tactics were
tested in this scoping; all Lean assessments are reasoning from the papers'
structure, marked as untested where they touch tactic behavior or scale.
Standard rules apply to any attack: full unconditional proofs only, standard
axioms only, zero sorries in any proof claim.
