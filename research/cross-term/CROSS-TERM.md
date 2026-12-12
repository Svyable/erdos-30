# Erdős #30 — cross-term `c·m²/log W`: cancellation identity + conditional reduction

Status: internal research, **REDUCTION / conditional**. No ε, no δ, no
coefficient for #30 claimed. ML/OWN = JCO remains the single open gate;
container not dispensed. No Palomar/upstream/external submission.

## Where this sits

PR #29 (`research/width-tail/WIDTH-TAIL.md` §1.3) isolated the flip:
for Sidon `L₀ = R₀' ⊂ [0,D]`, `|L₀| = m`, `D ≤ W m²`, prove
`∃ q ∈ [1/2,1], t ≤ S_q` with `deficit(q,t) ≥ c m²/log(2+W)`, or a
Sidon family with max deficit `O(m²/(log W)²)`. This note attacks the
summation route and pins exactly why it stops.

## Proved in Lean (`CrossTerm.lean`, zero sorry)

1. **Exact cancellation identity** (`deficit_eq_sq_add_cross`): at a
   dyadic shell of size `s` in a prefix of size `n`, cross tail
   `2sn - s²`, whole-atom shell count `shell`:
   `deficit = s² + 2(s(n-s) - shell)`. Shell-only counting keeps
   `s² ≳ m²/K²`; the missing `log W` factor is exactly
   `s(n-s) - shell`. `deficit_ge_iff_shell_le`: the target
   `deficit ≥ c m²/log(2+W)` at one scale is *equivalent* to shell
   non-refill `shell ≤ s(n-s) + s²/2 - c m²/(2 log(2+W))`. Killing
   the lemma requires refilling `s(n-s)` at every scale.
2. **Dyadic summation is sharp and insufficient** (`crossSum_eq`,
   `sum_deficit_ge`): `Σ_j (2 s_j n_j - s_j²) = m²` exactly, but the
   Sidon difference budget `Σ shell_j ≤ m(m-1)/2` (PR #24 §1) cancels
   it to `Σ deficit_j ≥ m` only. No `m²/log W` from dyadic shell-top
   thresholds + budget alone. Cluster family (PR #29 §1.2) shows why:
   dyadic deficits `≈ 2s²`, endpoint deficit `2sm - s² ≍ m²/log W`.
3. **Endpoint term** (`endpoint_deficit_ge`): at `t = D` the shell is
   empty; top shell `s ≥ m/K` gives deficit `≥ m²/K` outright.
4. **Conditional reduction** (`exists_deficit_ge_of_sum_le_log`): total
   deficit `≥ c m²` over `K ≤ log(2+W)` thresholds ⟹ some threshold
   `≥ c m²/log(2+W)`. The summation hypothesis is named, not assumed.

## Residual exact missing piece

Price prefix-endpoint thresholds `t = max L_q` (shell contamination
only from the next dyadic shell, since shell window is `(t, 2t]`), or
prove quantitative shell non-refill at one scale, or exhibit a Sidon
family with max deficit `O(m²/(log W)²)` killing the `1/log W`
candidate. Even if proved, width pricing alone gives
`Ω(w²/log N)` in profile class 𝒫 (PR #29 §1.3); C-ALIGN additionally
needs atom width `W = O(1)` or coexistence pricing. Two-joint Joint
1/2 unchanged.

Bridge intersections: math.NT 11B75/11N37 (Sidon) × math.CO (dyadic
shells, prefix/shell cancellation) × math.CA (log-width pricing) ×
math.OC (adversarial loop: falsifier vs shell square vs cross term) ×
68V15 (Lean finite core).
