# Erdős #30 — width-priced selection / tail pricing (Dec 11, cook front 5)

**Verdict: no uniform ε, no δ, no coefficient for #30 claimed.
ML/OWN = JCO remains the single open gate; container not dispensed.**
Labels: [Lean] [proved-written] [exact-computation] [input] [killed]
[open]. Inputs: PR #24 (C-ALIGN shell deficit, profile class 𝒫),
PR #26 (scale selection without width killed; `c(W)=O(1/log W)`,
`W=D/m²`, candidate sharp `c(W)≍1/log W`), PR #27 (finite unscaled edge pricing and tail comparison;
normalized edge and tail transfer remain open), PR #28 (two-joint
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

## 2. Tail pricing: finite larger-scale comparison [Lean]

Let T ⊆ (H, αH] be a finite lag set and s > α. The finite theorems
use the unscaled count density q = |T|/H and mass
b_s = Σ(d∈T) boxWeight(sH,d):

    (s−α)/s² · q ≤ b_s ≤ q/s.

These are tail_mass_comparable. Consequently
tail_priced_of_larger_mass_le proves that
b_s ≤ (s−α)δ/(2s²) implies q ≤ δ/2;
larger_mass_gt_of_tail_gt proves its contrapositive.
These finite statements remain valid.

For the Sidon normalization, set r = N^{1/4}, Q = r|T|/H,
and B_s = r b_s. Multiplying every term by the same nonnegative
r gives (s−α)Q/s² ≤ B_s ≤ Q/s. Thus the corresponding bound on
B_s is sufficient to control Q. If the parent lag weight satisfies
0 ≤ w(d) ≤ C/H, then its normalized tail mass is at most C Q;
the threshold must include this constant. An equivalence with
parent tail mass would additionally require a positive lower
lag-weight bound on this band.

This controls only the tail contribution. It does not close transfer
across α: the edge estimate after normalization is
μ_edge² ≤ 4C² r β, with β the normalized boxcar edge mass.
A fixed positive μ_edge therefore yields only a lower bound
proportional to 1/r on β. The kernel-comparability edge family has
zero tail mass but positive limiting normalized parent mass and
vanishing normalized boxcar mass.

The open tail input is strict larger-scale budget slack or a
pointwise present-density rate on actual near-extremal profiles.
A large normalized tail count forces a positive larger-scale mass
by the displayed comparison; it does not imply saturation of an
upper budget, and arbitrary α-transfer failure does not imply a
large tail count. A rate
#{missing lags in (H,αH]} = o(N^{1/2}),
when H ≍ N^{3/4} and lag weights are O(1/H), is sufficient for
normalized tail mass to vanish. Neither that rate nor the
normalized edge control is proved here.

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
