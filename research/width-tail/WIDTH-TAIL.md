# Erdős #30 — width-priced selection / tail pricing (Dec 11, cook front 5)

**Verdict: no uniform ε, no δ, no coefficient for #30 claimed.
ML/OWN = JCO remains the single open gate; container not dispensed.**
Labels: [Lean] [proved-written] [exact-computation] [input] [killed]
[open]. Inputs: PR #24 (C-ALIGN shell deficit, profile class 𝒫),
PR #26 (scale selection without width killed; `c(W)=O(1/log W)`,
`W=D/m²`, candidate sharp `c(W)≍1/log W`), PR #27 (kernel HIDE:
edge priced quadratically, tail exact residual), PR #28 (two-joint
spec, Joint 1/2 open). This note attacks the two next flips left by
#26/#27 and pins exactly where each stops.

## 1. Width-priced selection: square bound proved, log bound is the cross term

### 1.1 Dyadic-shell internal deficit [Lean: `WidthTail.lean`]

`exists_width_priced_shell`: `m` points assigned to `K` dyadic shells
`(X_k, 2X_k]` yield a shell `B` with `|B| ≥ m/K`, every pair sum
`> 2X_k`, every internal difference `≤ X_k`; internal tail
`|B|² ≥ (m/K)²`. Covering `[0, D]`, `D ≤ W m²`, by dyadic shells
above scale `m²` plus the bottom shell gives `K ≲ log₂ W + 2`, i.e.
an internal deficit `Ω(m²/(log W)²)` [proved-written instantiation].

**Exact label warning.** This is not the C-ALIGN deficit of #24/#26.
There the subcluster is a prefix `L_q`, `q ∈ [1/2,1]`, and the shell
term counts differences of the *whole* atom cluster
`|Δ(L₀) ∩ (t, S_q]|`, not of `B`. Differences from points above the
shell can cancel the internal tail, and in the falsifier/cluster
families they cancel it almost exactly at most thresholds. So §1.1
does not revive scale selection; it isolates the loss: shell-only
counting gives `(log W)⁻²`, the falsifier allows at most
`(log W)⁻¹`, and the missing factor `log W` must come from cross
terms (shell × prefix) surviving whole-atom shell cancellation.

### 1.2 Cluster family: deficit is Θ(m²/k), square bound not sharp [exact-computation]

`cluster_deficit.py` (seeded greedy Sidon, pair sums verified
distinct): `k` clusters of `s` points in intervals
`[3^j L, 3^j L + L)`, `L = 20m²`, `m = ks`, `log W ~ k log 3`.
Max C-ALIGN deficit over prefixes `q ∈ [1/2,1]` and thresholds `t`:

| k | s | m | log W | max deficit | deficit·k/m² |
|---|---|---|---|---|---|
| 3 | 12 | 36 | 5.29 | 720 | 1.667 |
| 4 | 12 | 48 | 6.33 | 1008 | 1.750 |
| 6 | 8 | 48 | 8.49 | 704 | 1.833 |
| 8 | 8 | 64 | 10.69 | 960 | 1.875 |
| 10 | 6 | 60 | 12.88 | 684 | 1.900 |
| 6 | 12 | 72 | 8.49 | 1584 | 1.833 |

Argmax at `q=1`, `t = diam(A)`, shell empty, tail `2sm − s²`:
top cluster × whole set. So on this family deficit `≍ m²/k ≍
m²/log W`, matching the falsifier upper rate; the `(log W)⁻²`
shell bound loses exactly the cross factor `|prefix|/|shell| ≍ k`.
Evidence only; no lower-bound theorem is claimed from computation.
Unequal cluster sizes (halving/doubling) tested the same way give
deficit·logW/m² ∈ [3.8, 6.4], no square-rate family found.

### 1.3 Residual, exact [open]

**Cross-term lemma (the flip).** For Sidon `L₀=R₀'⊂[0,D]`, `|L₀|=m`,
`D ≤ W m²`, prove `∃q∈[1/2,1], t≤S_q` with
`deficit(q,t) ≥ c m²/log(2+W)` for an absolute `c>0`, or exhibit a
Sidon family with max deficit `O(m²/(log W)²)` (killing the
`1/log W` candidate of #26 and making §1.1 sharp). Any proof must
use whole-atom shell cancellation quantitatively: at the argmax
threshold of §1.2 the shell is empty because `t=diam(A)`, and the
tail is a cross term; at intermediate prefixes the shell term is
`≈2·|above|·|prefix|` and cancels the cross tail unless shell sizes
drop. Summing `deficit(q_j,t_j)` over dyadic prefixes/thresholds
with the difference budget (#24 §1) is the natural route; the
summation inequality itself is what is missing. Even if proved,
in 𝒫 the atom width satisfies only `W=o(N^{1/4})` [input #24], so
`log W` can be `≍log N` and width pricing alone gives deficit
`Ω(w²/log N)`, not `Θ(w²)`: C-ALIGN additionally needs atom width
`W=O(1)` in 𝒫 or coexistence pricing of large `W` against
`d_N/v_N` (#26 flip 2), unchanged. Two-joint Joint 1/2 (#28)
unchanged; this is a Joint-2-side finite input at best.

## 2. Tail pricing: exact larger-scale dichotomy [Lean]

PR #27 residual: price missing lags `T ⊆ (H, αH]`, scaled count
`|T|/H` (equivalently `μ_tail` up to kernel constants), on 𝒫.

`tail_mass_comparable` [Lean]: for any larger scale `s>α`, the
boxcar mass at window `sH` over `T` satisfies

```
(s−α)/s² · (|T|/H)  ≤  Σ_{d∈T} boxWeight(sH,d)  ≤  (1/s)·(|T|/H).
```

`tail_priced_of_larger_mass_le` / `larger_mass_gt_of_tail_gt`
[Lean]: larger-scale mass `≤ (s−α)δ/(2s²)` implies `|T|/H ≤ δ/2`
(tail priced, α-transfer of #27 closes with quadratic edge loss);
contrapositively `|T|/H > δ/2` forces larger-scale mass
`> (s−α)δ/(2s²)`. The comparison is sharp up to the explicit factor
`s/(s−α)` on this band, so no lag-weight argument improves it.

**What this does/does not do.** It converts tail pricing into a
strict-slack statement at a larger scale, with exact threshold.
It does not prove slack: on 𝒫 the larger-scale budget is `O(1)`
(quadratic/quadrant budget [input]), not `o(1)`, and the threshold
`(s−α)δ/(2s²)` is small when `δ` is. Failure of tail pricing is
therefore not a dead end but a quantitative ML lower bound at
scale `s`: α-transfer failure ⟹ missing mass visible at every
larger scale `s>α` with constant `(s−α)/(2s²)·δ`. The residual is
exactly one of: (i) strict budget slack at some `s>α` below
`(s−α)δ/(2s²)` on 𝒫; (ii) present-density rate
`#{missing in (H,αH]} = o(N^{1/2})` from profile coexistence
(first-moment `λ(σ)` rate on `σ∈(1,α]`, #27); or (iii) a
near-extremal family with `Θ(N^{1/2})` missing tail lags, which by
the dichotomy automatically has larger-scale missing mass
`≥ const·δ` and kills α-transfer only, not ML. Note (iii) is now
constrained: such a family must simultaneously saturate the
larger-scale budget, i.e. it is an ML witness at scale `s`, so the
falsifier horn and the ML horn meet at larger scale.

Container-dispensed check: constraint yes (width `W` and tail band
defined from `A`/lags themselves); proof no (cross-term lemma and
𝒫 slack/rate both open; certificate win condition `9ab<8` exact,
unchanged [input]). No Palomar/upstream/external/new repos.

## 3. Bridge intersections (arXiv × MSC)

math.NT (11B75 Sidon, 11N37) × math.CO (dyadic shells, prefix/shell
cancellation, greedy cluster Sidon) × math.CA (boxcar lag weights,
larger-scale budget) × math.OC (adversarial loop: falsifier width
price vs shell square vs cluster cross term; tail dichotomy
threshold) × math.PR (renewal profile atom width in 𝒫) × 68V15
(Lean finite core). Code stack NT×CO×CA×OC×PR.
