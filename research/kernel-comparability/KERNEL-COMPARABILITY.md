# S11 kernel comparability: boxcar ML ↔ ML_{K̄} — verdict

**Status: one direction proved (finite/scalar Lean core + written
asymptotic), the other direction killed as stated and reduced to a
finite check on the specific parent. No Sidon bound, no `δ`, no
coefficient below `2√2/3` is claimed.** Lean:
`KernelComparability.lean` in this directory (standard axioms, zero
sorry; workflow `.github/workflows/kernel-comparability.yml`).
JCO ≡ ML_{K̄} (same constant, Front D) is consumed as input, so
everything below about ML_{K̄} is about JCO's gate too — one gate,
not two.

## 1. Exact objects

Boxcar: window `H = ⌊N^{3/4}⌋`, lag weight
`C_box(d) = (H−d)/H² = (1/H)(1−d/H)`, `1 ≤ d < H`;
`d_N^{box} = N^{1/4} ∑_{d ∉ Δ(A)} C_box(d)`.
Parent kernel `K̄`: symmetrized finite-block system
`(λ_r, p̄^{(r)})`, `p̄^{(r)}` probability vectors on `m` blocks over
the same window `H` (support-scale pin, §4), lag weight
`C_{K̄}(d) = ∑_r λ_r ∑_i p̄_i p̄_{i+d}` (discrete autocorrelation,
`p̄_i` = per-site mass); `d_N^{(K̄)}` likewise. Both share the
`N^{1/4}` scale and the missing-lag set; comparability of the
`d_N`'s is therefore pointwise comparability of lag weights.

Per-site density: block mass `P_q` over a block of width `H/m` gives
`p̄_i = m·P_q/H` on block `q`, i.e. density `φ = m·P_q` in
`p̄_i = φ/H` units. Finite `m` ⟹ `φ` is a fixed piecewise-constant
function, bounded above by `M := m·max_{r,q} P_q^{(r)} < ∞`
(parent-dependent), bounded below by `m₀ := m·min_{r:λ_r>0,q} P_q^{(r)}`,
which may be `0`.

## 2. Proved direction: ML_{K̄} ⟹ boxcar ML (the load-bearing one)

Lean (`lagWeight_le_of_density_le`, `missingMass_le_of_density_le`,
`eventually_ge_of_le_mul`): if `0 ≤ p_i ≤ M/H` on the window then for
every lag `d < H`,

  `C_p(d) ≤ M² · C_box(d)`, hence `d_N^{(K̄)} ≤ M² · d_N^{box}`

over any finite missing-lag set inside the window. Therefore
`liminf d_N^{(K̄)} ≥ δ ⟹ liminf d_N^{box} ≥ δ/M²` on any family
(the `liminf` step is the same pointwise inequality; Lean checks the
eventual-bound form). **This is exactly the direction Theorem C*
consumes**: a δ proved for the combined-certificate kernel (=
JCO's δ) transfers to boxcar ML with explicit constant `1/M²`,
`M = m·max block mass` of the chosen parent. No lower-density,
positivity, or profile hypothesis is needed. Hypotheses crossed:
bounded density only, automatic for a fixed finite-block parent.

## 3. Killed as stated: boxcar ML ⟹ ML_{K̄} for "every fixed parent"

Lean (`not_lower_comparable_all_kernels`): the symmetric probability
kernel `p = (1/2, 0, 0, 1/2)` on `H = 4` has `C_p(1) = 0` while
`C_box(1) > 0`. So no `c₁ > 0` gives `c₁·C_box ≤ C_p` for all
kernels, even symmetric probability kernels: S11's two-sided
comparability for an arbitrary fixed parent is **false**. Missing
mass can hide at lags where `C_{K̄}` vanishes while boxcar sees it.

What rescues it, exactly (Lean `lagWeight_ge_of_density_ge`,
`missingMass_ge_of_density_ge`): if density is bounded below,
`p_i ≥ m₀/H` with `m₀ > 0` on the whole window, then
`m₀²·C_box(d) ≤ C_p(d)` for all `d < H`, hence
`m₀²·d_N^{box} ≤ d_N^{(K̄)}` and boxcar ML(δ) ⟹ ML_{K̄}(m₀²δ).
Sufficient, not necessary: the sharp condition for a fixed parent
is `inf_{σ∈[0,1)} c_{K̄}(σ)/(1−σ) > 0` for the continuum lag
profile `c_{K̄}(σ) = ∫₀^{1−σ} φ(x)φ(x+σ)dx`, a finite check
(`c_{K̄}` piecewise linear in `σ` for piecewise-constant `φ`;
endpoint limit `σ→1` is `φ(0⁺)φ(1⁻) = (m·P₀)²` by symmetry, so
`P₀ > 0` is necessary; interior zeros of `φ` are fatal iff some
`σ` has `c_{K̄}(σ) = 0`).

Also killed (Lean `not_upper_comparable_uniform`): upper
comparability with a kernel-**independent** constant. Endpoint
kernels `(1/2,0,…,0,1/2)` have `C_p(H−1) = 1/4` vs
`C_box(H−1) = 1/H²`. The parent-dependent `M²` in §2 is necessary.

## 4. Residuals (not crossed)

- **Support scale α.** §2–3 pin both kernels to the same window
  `H`. If the parent's smoothing window is `αH`, `α ≠ 1`: for
  `α > 1`, lags in `[H, αH)` contribute to `d_N^{(K̄)}` but not
  boxcar (upper comparability fails pointwise; rescue needs
  missing mass in `[H,αH)` = `o(1)` on `𝒫` — first-moment
  `λ(σ)≡0` for `σ<√2` suggests but does not prove it; this is the
  HIDE-type residual). For `α < 1`, lags in `[αH, H)` are invisible
  to `K̄` (lower comparability fails). **Next flip (cheap):** pin
  the constant in the parent's `H ≍ N^{3/4}` against boxcar
  `⌊N^{3/4}⌋`; if `α ≠ 1`, restate S11 with the tail-mass
  hypothesis explicit.
- **Specific parent check.** For each priced parent (Front B),
  compute `M = m·max P_q` (gives the §2 constant) and
  `min_σ c_{K̄}(σ)/(1−σ)` (decides §3 for that parent). Finite,
  exact-rational if the parent is. If the minimum is `> 0`, S11 is
  closed two-sided for that parent; if `= 0`, the zero lag band is
  exactly where a boxcar-ML falsifier would hide from `K̄`, and
  only the §2 direction survives.
- **Mixture:** `C_{K̄} = ∑ λ_r C_{p̄^{(r)}}`; §2 applies with
  `M = max_r M_r`; §3 needs one component with `λ_r > 0` and
  positive lower profile, or the mixture profile check above.
- `𝒫`-restriction, `o(1)` terms, and ML/JCO δ itself: untouched.
  Comparability transfers δ between kernels; it does not produce δ.

## 5. Bridge bookkeeping

- **Crossed:** ML_{K̄} ⟹ boxcar ML, explicit constant, Lean finite
  core; direction bookkeeping machine-checked (the free direction
  is the one Theorem C* needs).
- **Killed:** two-sided comparability for arbitrary parents;
  kernel-independent upper constant.
- **Residual:** α-pin / tail mass; per-parent lower-profile finite
  check for the reverse direction; δ itself (ML/OWN, unchanged).

## 6. α-pin attacked (Dec 11): α = 1 cannot be pinned for free

**Status: obstruction + exact residual. No `δ`, no coefficient
below `2√2/3` claimed; reverse per-parent `δ` untouched.**
Lean additions in `KernelComparability.lean` (standard axioms,
zero sorry): `boxWeight_le_of_lt_threshold`,
`missingMass_alpha_split`, `uniform_lagWeight_edge`,
`not_alpha_edge_comparable`, `alpha_tail_not_comparable`.

The parent window is `H ≍ √(a/b) N^{3/4}` (phase1 pin:
`H ≈ √(a/b)N^{3/4}`), so against boxcar `⌊N^{3/4}⌋` the scale is
`α = √(a/b)`, not pinned to `1` by the framework. Transfer across
`α ≠ 1` without extra hypotheses is **false**, already at `α = 2`
with a uniform bounded-density kernel:

- **Edge:** at lag `H-1` (inside the boxcar window) the uniform
  `2H`-kernel weight is `(H+1)/(4H²)` vs boxcar `1/H²`, ratio
  `(H+1)/4 → ∞` (`not_alpha_edge_comparable`). Missing mass in the
  edge band `d ≈ H` is seen at `α`-scale and nearly invisible at
  boxcar scale. Scaling form: missing lags = last `~N^{1/2}` lags
  below `H` give `d_N^{(α)} ≍ const > 0` but `d_N^{box} = o(1)`.
- **Tail:** lag `H` has positive `2H`-kernel weight and
  `boxWeight H H = 0` (`alpha_tail_not_comparable`).

**Sufficiency with residual explicit** (`missingMass_alpha_split`):
for `T < H ≤ H'`, density `≤ M/H'`,
`mass_K(H') ≤ M²[(H/(H-T))·mass_box,H(missing < T) + mass_box,H'(missing ≥ T)]`.
So ML transfer across `α` holds iff the edge+tail term
`N^{1/4}·mass_box,αH(missing lags ≥ T)` is `o(1)` for some
`T = (1-ε)H` (then constant `1/ε`), i.e. exactly a HIDE-type
edge/tail missing-mass estimate on `𝒫`. That estimate, the
per-parent lower-profile check (§4), and `δ` itself remain open.
Next flip: prove edge+tail `o(1)` on near-extremal `𝒫` from
first-moment/`λ(σ)` data, or exhibit a near-extremal family with
edge-concentrated missing mass (which would kill α-transfer, not
ML itself).
