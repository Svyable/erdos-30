# Front 1 — Structure classification over coefficient (Erdős #30 Sidon)

**Verdict.** The classification theorem can now be stated with the corner
exactly isolated, and two pieces previously listed as missing are proved
here: **(i) V-LSC** — every profile-class family has
`liminf v_N ≥ budget`, from (P1) alone by Fatou (SPEC-REDUCTION §4 flagged
this as an extra lemma "not assumed"); **(ii) λ(σ) ≡ 0** — the lag-space
first-moment frontier is exactly tight on `(0,√2)`, proved from the renewal
autocorrelation derivative (PACKING-TENSION Lemma L0, previously numerical).
What remains missing is exactly one corner-exclusion statement, ML/OWN
(`liminf d_N ≥ δ > 0` in the profile class), plus the inverse-completeness
hypothesis audit B′ delimiting scope. No uniform `ε`, no new coefficient,
and no `δ` is claimed. The coefficient is a shadow of the frontier:
`η_N = d_N + (v_N − budget) + o(1)`, both summands asymptotically `≥ 0` in
the profile class, and ML/OWN is precisely the statement that the corner
`(0, budget)` of the achievable `(d, v)` region is excluded by a uniform
margin.

Certification labels: **[proved-written]** = proof in this file from stated
inputs; **[input]** = consumed established input, not re-proved;
**[Lean]** = `ParetoScalar.lean`, exit 0, axioms
`propext, Classical.choice, Quot.sound`, zero sorry (scalar algebra only);
**[computational]** = exact-arithmetic inputs transformed by
`pareto_check.py` / `results.json`; **[open]** = named missing lemma.

## 1. Pinned scalings (from source files, not re-chosen)

Boxcar system is canonical (SPEC-REDUCTION §1): `H = ⌊N^{3/4}⌋`,
`C(d) = (1/H)(1 − d/H)` for `1 ≤ d < H`, `Q ≡ 1`, hence **`B ≡ 0` exactly**
and the scaled endpoint defect `b_N := N^{−1/4}B_N ≡ 0`. The three-defect
Pareto frontier therefore collapses to the plane `b = 0`; a genuine
3-simplex `d_K + v_K + b_K = √(ab) − c_N + o(1)` exists only for a general
Hou–Zhao kernel `K`, where `D_K` is a different quantity and no statement
below transfers without re-pinning. All classification content is in

```
d_N := N^{1/4}D_N,   v_N := (N^{1/4}/2)V_N,   c_N := (k_N − √N)/N^{1/4},
floor := 2√2/3 = 0.9428090415…,   budget := 1 − floor = 0.0571909584…,
η_N := floor − c_N        (coefficient deficit).
```

Identity **[input, b87f092]**: `c_N = 1 − d_N − v_N + o(1)` when
`k_N = √N + O(N^{1/4})`, `d_N, v_N ≥ 0`. Profile class `𝒫` = (P0) `c_N`
bounded; (P1) vague convergence of both endpoint empirical measures at
scale `M*_N = ⌊√2 N^{3/4}⌋` to `ν = (1/2)dU`, `U` the uniform-`[0,1]`
renewal function, count form
`#{a : a−1 ≤ tM*_N} = (U(t)/√2 + o(1))N^{1/4}` each end, each fixed `t`;
(P2) middle uniformity + no transition-scale gap (SPEC-REDUCTION §2).
Explicitly **not** in `𝒫`: `c_N → floor`, `d_N → 0`, `v_N → budget`
(including any of these is circular). Nonemptiness of `𝒫` is open
**[input]**; every statement about `𝒫` below is conditional in that sense,
and if `𝒫` were empty the content would be carried by emptiness + B′.

## 2. The classification theorem, verbatim

**Theorem C (classification, proved part).** *Let `(A_N)` be a family in
`𝒫`. Then, with the notation of §1:*

1. *(Profile)* Both endpoint clusters have mass `(1/√2 + o(1))N^{1/4}` in
   strips `o(N^{3/4})`, rescaled endpoint measures converge vaguely to
   `ν = (1/2)dU` at both ends, the middle is uniform in the sense of (P2),
   and the two clusters saturate the bulk budget `Σα_i² ≤ 1`
   (`1/2 + 1/2 = 1`). **[input: inverse theorems, bulk budget]**
2. *(V-frontier / V-LSC)* `liminf v_N ≥ budget = 1 − 2√2/3`, with the
   endpoint smoothed density converging a.e. to
   `φ(x) = (U(x) − U(x − 1/√2))/√2` and
   `∫₀^∞ (φ−1)² = 1/√2 − 2/3`. **[proved-written §3 + input V-tightness]**
3. *(Pareto identity)* `η_N = d_N + (v_N − budget) + e_N` with
   `e_N = (c_N² − 3c_N + 1)/(2N^{1/4}) + O(N^{−1/2})` uniformly for bounded
   `c_N`; in particular every subsequential limit point `(d*, v*, c*)`
   satisfies `d* ≥ 0`, `v* ≥ budget`, `floor − c* = d* + (v* − budget)`.
   The achievable limit region in `𝒫` lies in the quadrant
   `[0,∞) × [budget,∞)`, its lower-left corner is `(0, budget)`, and
   `c* = floor` iff `(d*, v*) = (0, budget)`. **[proved-written §4; scalar
   step Lean]**
4. *(Stability)* Within `𝒫`: `η_N → 0 ⟺ d_N → 0 and v_N → budget`
   (joint vanishing on the same family; `b_N ≡ 0` automatic), and
   quantitatively `d_N ≤ η_N + o(1)`, `v_N − budget ≤ η_N + o(1)` with
   family-dependent `o(1)`. **[proved-written §4; scalar step Lean]**
5. *(Lag frontier)* The profile first-moment missing rate at lag
   `d = σH` is `λ(σ) ≡ 0` for `σ ∈ (0, √2)`; the actual missing-mass
   measures `m_N(E) = N^{−1/2}Σ_{d/H∈E, d∉Δ(A_N)}(1 − d/H)` have total
   mass `d_N + o(1)` and no mass escapes to lag `0`:
   `lim_{ε→0} limsup_N m_N([0,ε]) = 0`. Missing mass, if `Θ(1)`, lives at
   lags `d ≍ H`; hiding near `σ = 1` is **not** excluded.
   **[proved-written §5; localization from input bulk budget]**
6. *(Excluded sub-corners)* If moreover `A_N` is a lift of a cyclically
   Sidon set for all large `N`, then `liminf d_N ≥ 1/2` and
   `limsup c_N ≤ floor − 1/2 = 0.4428090415…`. **[input cyclic lemma +
   §3; scalar step Lean]**

**Theorem C\* (full classification, conjectural completion).** *There
exists `δ > 0` such that every family in `𝒫` has `liminf d_N ≥ δ`
(equivalently: the corner `(0, budget)` is uniformly excluded; every
limit point satisfies `d* ≥ δ`, `v* ≥ budget`,
`c* ≤ floor − δ`). Together with inverse completeness B′ (§6), every
floor-approaching sequence lies in `𝒫`, hence no such sequence exists and
`∃ε > 0` with `|A| ≤ √N + (floor − ε)N^{1/4}` for all large `N` and all
Sidon `A ⊆ [1,N]` — the uniform `ε` as corollary, non-explicit unless
ML/OWN and B′ are quantitative.*

Scope delimitation, exact: Theorem C covers `𝒫` only. Families outside
`𝒫` (Singer-native, D=0 anti-profile, greedy) satisfy the Pareto identity
(§4, it needs only bounded `c_N`) but not clause 2 — their `v_N` is not
bounded below by `budget` via profile, and in practice sits far above it
(§7). Whether every near-extremal family is in `𝒫` is B′, open as an
audit (§6), **not** absorbed into Theorem C.

## 3. Proof of V-LSC (clause 2) — new

Only (P0)+(P1) are used; (P2) is not needed. Write windows
`cnt_j = #{a ∈ A_N : j−H+1 ≤ a ≤ j}`, `V = Σ_j (cnt_j/H − k_N/M)²`,
`M = N+H−1` **[input definition, measure.py]**. Fix `R > 0` and set
`ψ_N(x) = √N(cnt_{⌊xM*_N⌋}/H − k_N/M)` for `x ∈ [0,R]`.

*Pointwise convergence a.e.* For fixed `x ∈ (0,R]`, `x ≠ a := 1/√2`:
`cnt_{⌊xM*_N⌋}` counts points in `((x−a)M*_N + o(M*_N), xM*_N]`
(since `H/M*_N → a`). By the (P1) count form squeezed between fixed
`t = x±ε` (resp. `x−a±ε` when `x > a`; empty lower end when `x < a`),
using continuity of `U` on `(0,∞)`,
`cnt = (N^{1/4}/√2)(U(x) − U(x−a)) + o(N^{1/4})` with `U ≡ 0` on
`(−∞,0)`. Hence `√N·cnt/H → (U(x)−U(x−a))/√2 = φ(x)`, and
`√N·k_N/M → 1` by (P0). So `ψ_N(x) → φ(x) − 1` for a.e. `x ∈ [0,R]`
(exceptions `x = 0, a`, where the atom of `ν` sits).

*Fatou.* `(N^{1/4}/2)Σ_{j ≤ RM*_N}(cnt_j/H − k_N/M)²
= (√2/2 + o(1))∫₀^R ψ_N² dx`, so
`liminf` of the left-end contribution is `≥ (√2/2)∫₀^R(φ−1)²`.
The right end is identical by reflection; the two window ranges are
disjoint for large `N`. Dropping all other (nonnegative) terms of `V`,
`liminf v_N ≥ √2∫₀^R(φ−1)²` for every fixed `R`; `R → ∞` and
`∫₀^∞(φ−1)² = 1/√2 − 2/3` **[input, renewal-tightness, exact]** give
`liminf v_N ≥ √2(1/√2 − 2/3) = budget`. ∎

Remark: this removes "V-LSC" from the missing list and upgrades
SPEC-REDUCTION §4 step 1: joint vanishing now holds for **every**
near-extremal family in `𝒫`, not only floor-approaching ones via the
inverse proof's `L²` step. It gives no rate: the Fatou gap
`v_N − budget` is exactly the escaping/singular V-mass (bulk Poisson mass,
endpoint concentration), unquantified — that is QINV in §6.

## 4. Pareto identity, finite correction, stability (clauses 3–4)

From `c_N = 1 − d_N − v_N + o(1)` **[input]** and `budget + floor = 1`:
`η_N = floor − c_N = d_N + (v_N − budget) + e_N` **[Lean:
`pareto_identity`]**. Finite correction: the exact identity
`M[1 + (k−1)/H] − k² = 2MD + MV` **[input]** gives
`d_N + v_N = (N^{1/4}/2M)[M + M(k−1)/H − k²]`; expanding at
`k = √N + cN^{1/4}`, `H = N^{3/4} + O(1)`, `M = N + H − 1`, bounded `c`,
yields `e_N := η_N − d_N − (v_N − budget)
= (c² − 3c + 1)/(2N^{1/4}) + O(N^{−1/2})` **[proved-written, elementary
expansion]**. Clauses 3–4 follow from `d_N ≥ 0`, clause 2, and the
identity **[Lean: `stability_of_near_extremal`, `corner_exclusion`]**.
Note the frontier is a *quadrant with a corner*, not a curve: `d` and
`v − budget` do not trade off against each other at first order — both
must vanish at the corner, and `η` is their sum. Any purported
near-extremal family must therefore pay in both currencies simultaneously;
paying in only one (D=0 anti-profile pays `v − budget ≈ 0.848`; Singer
pays both) is exactly what §7 measures.

## 5. Lag frontier λ(σ) ≡ 0 (clause 5) — L0 proved

Profile first moments (PACKING-TENSION §3 **[input]**): with middle
density profile `f(s) = ½U′(s/√2)` (`s` in `H`-units), the predicted
missing rate at lag `σH` is
`λ(σ) = σ − 2∫₀^∞[f(s)f(s+σ) − 1]ds − √2 f(σ)`.
**Claim [proved-written]: `λ(σ) = 0` for `σ ∈ (0, √2)`.**

*Proof.* Put `a = σ/√2 ∈ (0,1)`, `g = U′` (renewal density, `g = e^t` on
`(0,1)`, `g → 2` exponentially), `h = g − 2` on `(0,∞)`. Substituting
`s = √2 t`, `f(s) = ½g(t)`:
`λ/√2 = a − ∫₀^∞[½g(t)g(t+a) − 2]dt − ½g(a)`.
Since `½g(t)g(t+a) − 2 = ½h(t)h(t+a) + h(t) + h(t+a)`,
`∫₀^∞h = −1/3` (from `U(t) = 2t + 2/3 + o(1)`), and `g(a) = e^a`,
elementary algebra reduces `λ = 0` to
`∫₀^∞ h(t)h(t+a)dt = e^a − 2a − 2/3`. **(†)**
Now `h = u′` where `u(t) = U(t) − 2t − 2/3`, and renewal-tightness
**[input, proved there]** gives for `C(a) = ∫₀^∞u(t+a)u(t)dt`,
`0 < a < 1`: `C′(a) = a² + 4a/3 − 4e^a/3 + 23/18`, hence
`C''(a) = 2a + 4/3 − 4e^a/3`. Integration by parts (exponential decay of
`u, u′` **[input]**):
`C''(a) = ∫₀^∞u′′(t+a)u(t)dt = −u′(a)u(0) − ∫₀^∞h(t)h(t+a)dt`
with `u(0) = 1/3`, `u′(a) = e^a − 2`. Thus
`∫hh_a = −C''(a) − (e^a−2)/3 = e^a − 2a − 2/3`, which is (†). ∎

So lag tightness is the *derivative* of V-tightness: same renewal
mechanism, same hypothesis `a < 1` (window shorter than interarrival
support). It certifies first moments cannot force `δ` — marginals balance
pointwise in `σ`, not just in aggregate — and it is a statement about the
profile, **not** about actual occupancy: actual BB pair correlations at
lag `σH` are ownership data that (P1)/(P2) do not determine. Localization
away from `σ = 0` is PACKING-TENSION §2 **[input bulk budget]**:
missing count below any `h = o(H)` is `o(√N)`, whence the stated
`lim_{ε→0}limsup m_N([0,ε]) = 0` by diagonalization. No analogue at
`σ = 1`: weighted mass could a priori hide where `1 − σ` is small
(SPEC-REDUCTION L2); excluding that is missing lemma HIDE (§6).

## 6. Missing lemmas, ranked by leverage

**ML/OWN (rank 1; the one lemma that flips the outcome) [open].**
*∃δ > 0 such that every family in `𝒫` has `liminf d_N ≥ δ`.*
Equivalent forms: (ML) `limsup N^{−1/2}[Σ_{0<y−x<H}(1−(y−x)/H) − (H−1)/2]
≤ −δ` on `𝒫` (weighted short-pair count below slot count; BULK-EXTENSION
§6.1); (OWN) there exist a finite set of lag relations
`ℛ = {(σ₁,…,σ_r; τ₁,…,τ_r)}` with an exact linear relation (e.g.
`σ₃ = σ₁ + σ₂`), ownership types `τ_i ∈ {EE, EB, BB}`, and `ε, c > 0`
such that every `A ∈ 𝒫`, `N` large, either has missing count
`≥ c√N` in some lag window `[σH,(σ+ε)H]`, or carries density `≥ c`
(in `√N` units) of integer lag patterns satisfying `ℛ` with types `τ_i`
that are forbidden in any Sidon set — where "forbidden" must mean a
genuine repeated difference, since T1–T3 as labels have zero content
beyond the Sidon definition **[input, finite-compactness]** and
owner-location does not discriminate **[input, Fang stress test]**.
Scale: deficit `Θ(√N)` weighted missing at lags `d ≍ H`, i.e. `Θ(1)` in
`d_N`; per-family `δ` and uniform `δ` are equivalent by diagonalization
**[input, SPEC-REDUCTION §3]**, explicit `δ` is strictly stronger.
Dead routes not to reopen: bulk-budget extension (wrong monotonicity),
first-moment packing (λ ≡ 0, §5), cross-pair counting, soft ownership
survival (refuted), finite tests T1–T3 as cover, finer kernel grids.

**B′ (rank 2; scope) [open audit].** *Every sequence with
`c_N → floor` lies in `𝒫` after passing to a subsequence* — i.e. the
boundary-renewal + uniform-bulk inverse theorems' hypotheses are implied
by `c_N → floor` alone, excluding exotic saturating families (single
interior cluster `α = 1`; asymmetric endpoints `α_L² + α_R² = 1`,
`α_L ≠ 1/√2`). Status conflict in sources, delimited exactly:
SPEC-REDUCTION §3(b) reports this established at written level for `𝒫`
as pinned; FINITE-COMPACTNESS §4.2 reports it open pending hypothesis
audit. Theorem C does not depend on the resolution; Theorem C\*'s
corollary `ε` does. Without B′, ML/OWN excludes the corner only inside
`𝒫`.

**QINV (rank 3; explicitness) [open].** *∃ modulus `ω(η) → 0` such that
`η_N ≤ η`, `N` large (all Sidon `A_N`, no `𝒫` assumed), implies (P1)/(P2)
errors `≤ ω(η)`, `v_N ≥ budget − ω(η)`, `d_N ≤ η + ω(η)`.*
Needed only for explicit `ε` and uniform-in-`η` classification; the
qualitative `ε` follows from ML/OWN + B′ by contradiction. §3's Fatou
argument is the non-quantitative shadow of the `v_N` clause.

**HIDE (rank 4; localization strengthening) [open].** *∃θ ∈ (0,1),
δ′ > 0: every family in `𝒫` has
`liminf N^{−1/2}#{missing d : θH ≤ d ≤ (1−θ)H} ≥ δ′`.*
Sufficient for ML/OWN (`δ = θδ′`), not known necessary: missing mass
hiding at `d ≈ H` where weight `1 − d/H` is small is not excluded by
anything proved. Its value is as OWN's interface (band-localized joint
ownership), not as progress by itself.

## 7. Falsification tests [computational]

`pareto_check.py` transforms exact-arithmetic measurements from prior
burners; `results.json` holds full output. Prediction tested:
`η_N − [d_N + (v_N − budget)] = e_N ≈ (c²−3c+1)/(2N^{1/4})` (bounded `c`
only), and frontier position `(d, v − budget)` vs corner `(0,0)` in
excess coordinates.

| family | N | c | d | v−budget | η | resid | resid pred |
|---|---:|---:|---:|---:|---:|---:|---:|
| Singer-native | 65536 | −0.250 | 0.186 | 0.951 | 1.193 | 0.0558 | 0.0566 |
| Singer-native | 250000 | 0.000 | 0.258 | 0.663 | 0.943 | 0.0224 | 0.0224 |
| Singer-native | 10⁶ | −0.063 | 0.167 | 0.820 | 1.006 | 0.0188 | 0.0189 |
| Singer p=251 | 63253 | 0.031 | 0.179 | 0.703 | 0.911 | 0.0289 | 0.0286 |
| Bose–Chowla p=251 | 63000 | 0.000 | 0.239 | 0.672 | 0.943 | 0.0318 | 0.0315 |
| Ruzsa p=251 | 62750 | −0.032 | 0.220 | 0.720 | 0.974 | 0.0347 | 0.0346 |

Residual matches the finite correction to `≤ 8×10⁻⁴` at these `N`
(difference `O(N^{−1/2})` as predicted). Readings: every known ratio-1
family sits at `d ≈ 0.17–0.26`, `v − budget ≈ 0.66–0.95` — far from the
corner in **both** coordinates, no decay trend; Singer `d → 1/6` is
predicted exactly by its lag rate `λ_S(σ) = σ`,
`∫₀¹(1−σ)σ dσ = 1/6` **[proved-written, PACKING-TENSION §3]**, vs profile
`λ ≡ 0` (§5): the entire classification gap is the difference between
these two lag frontiers plus ownership correlations. D=0 anti-profile
(Singer orbit p=97, exact census **[input]**): `d = 0`, `v = 0.905`,
`c = +0.050`; Pareto predicts `η ≈ 0 + 0.848 + e_N`, measured
`η = 0.893` — D vanishes only by paying full V-excess, exactly as clause 4
requires; it falsifies nothing (no profile). Orbit frontier vs cyclic
bound (clause 6 mechanism, finite form
`d ≥ w²N^{1/4}(H−2s−1)/H²`, `w = 7`, `H = 963`): strip `s ≤ 288`
(`0.3H`) forces census-min `d = 0.367 ≥` bound `0.201`; `s ≤ 385`:
`0.244 ≥ 0.100`; bound vacuous for `s ≥ H/2` where census min is still
`0.127`. Bounded search/census = clue, not obstruction; no candidate
family approaches the corner, and none falsifies ML/OWN or Theorem C.

## 8. Certification ledger

- **[proved-written here]** V-LSC (§3, from (P1) + V-tightness input);
  Pareto identity + finite correction + stability (§4); λ(σ) ≡ 0 on
  `(0,√2)` (§5, from `C′(a)` input).
- **[Lean]** `ParetoScalar.lean`: `pareto_identity`,
  `corner_exclusion`, `stability_of_near_extremal`, `cyclic_corner` —
  exit 0 (Lean v4.35.0-rc2, prebuilt Mathlib), axioms
  `propext, Classical.choice, Quot.sound`, zero sorry. Scalar algebra
  only; no analysis formalised. Log: `lean-verify.log`.
- **[computational]** §7 table + orbit bounds + λ/autocorrelation numeric
  cross-checks (`|λ| ≤ 6.2×10⁻⁴` grid artifact, consistent with §5;
  `pareto_check.py`, `results.json`).
- **[input, written, not Lean]** three-defect identity (b87f092);
  V-tightness `I = 1/√2 − 2/3` and `C′(a)` (renewal-tightness);
  boundary-renewal + uniform-bulk inverse; bulk cluster budget;
  cyclic-lift lemma `liminf d_N ≥ 1/2`; Singer/orbit measurements.
- **[open]** ML/OWN (rank 1), B′ audit (rank 2), QINV (rank 3),
  HIDE (rank 4); nonemptiness of `𝒫`.
- No PR opened: proved pieces are written-level analysis + scalar Lean,
  not a clean certified landing in `Svyable/erdos-30`; staged locally per
  rules. No merges, no Palomar/upstream/external actions.
