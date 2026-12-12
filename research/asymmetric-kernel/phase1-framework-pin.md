# Phase 1A — Hou–Zhao framework pin + minimal asymmetric extension (Erdős #30)

**Status labels:** [PINNED] = exact from source · [DERIVED] = proved/checked here by
direct manipulation of pinned formulas (written-level, not Lean-checked) ·
[CHOICE] = our formulation where sources are silent · [UNVERIFIED] = claimed in
sources, not established there. No LP run, no new bound claimed.

## 0. Sources

1. Hou–Zhao, arXiv:2607.01169v3, §2 (Theorem 2.1 — called "Lemma 2.1" in local
   briefs; same statement), §3.1 (boundary QP). Fetched via public arXiv PDF text.
2. `~/workspace/erdos-cook/hou-zhao-attack/research/HOU-ZHAO-SCOPE.md` §2–§3
   (firsthand transcription + proof skeleton).
3. `~/workspace/erdos-cook/hou-zhao-attack/HouZhao.lean` (`vectorSmoothingStatement`,
   a Prop, unproved).
4. `~/workspace/erdos-cook/erdos-30/research/hou-zhao-optimize/README.md` +
   `search/check_cert.py` + `search/optimize.py` (Track B; exact checker + QP).
5. Bridges S014/E016 (+S029, S160): `~/workspace/bridges-1000/BRIDGES-1000.csv`
   lines 315, 517; `~/workspace/bridges-1000/SYNTHESIS.md` "Recommendation".

All sources agree formula-for-formula. Discrepancies are only naming
(Lemma vs Theorem 2.1) and the ambient set: paper `F(N)` over `{0,…,N−1}`,
repo `h N` over `{1,…,N}` (translation gap, HOU-ZHAO-SCOPE §3).

## 1. The symmetric framework [PINNED]

Fix integers `m, L, R ≥ 1`, `n := Lm`. Objects:

- **Kernels** `p^(r) = (p_0^(r),…,p_{m−1}^(r))`, `1 ≤ r ≤ R`: **symmetric
  probability vectors**
  `p_i^(r) ≥ 0`, `Σ_i p_i^(r) = 1`, **`p_i^(r) = p_{m−1−i}^(r)`** ← the symmetry.
- **Mixing weights** `λ_r ≥ 0`, `Σ_r λ_r = 1`.
- **Boundary vectors** `w^(r) = (w_0^(r),…,w_{n−1}^(r))`, **real entries,
  no sign constraint**, extended by `w_j^(r) = 1` for `j ≥ n`.

**Covering inequalities** (paper eq. (2)):
```
(1)   Σ_r λ_r Σ_{i=0}^{m−1} p_i^(r) w_{q+i}^(r) ≥ 1      for 0 ≤ q ≤ n.
```
Only the λ-mixture must cover; individual pairs may violate (deficits
`d_r(q) = 1 − Σ_i p_i^(r) w_{q+i}^(r)` need only satisfy `Σ_r λ_r d_r(q) ≤ 0`).
`q = n` is automatic equality (all tail values 1, normalizations), so the
nontrivial constraints are `q = 0,…,n−1`.

**Functionals / objective:**
```
(2)   a := m Σ_r λ_r Σ_i (p_i^(r))²                         (kernel energy, a ≥ 1)
(3)   b := 1 + 2·( (1/m) Σ_r λ_r Σ_{j=0}^{n−1} (w_j^(r))² − L )   (boundary cost)
(4)   γ := √(ab)
```
**Theorem 2.1:** if (1) holds and `b > 0`, then
`F(N) ≤ N^{1/2} + γ N^{1/4} + O(1)` (constant depends on certificate, not N).
`R = 1` is scalar smoothing.

**Normalization reading [DERIVED]:** `a` is scale-free (`p_i ≈ ρ(i/m)/m` gives
`a → ∫₀¹ρ²`); the `1/m` in `b` makes `(1/m)Σ_j (w_j)² ≈ ∫₀ᴸ W²`. Continuum
shadow: symmetric density `ρ(x)=ρ(1−x)`, `∫ρ=1`, covering
`∫₀¹ ρ(x)W(t+x)dx ≥ 1` for `t∈[0,L]`, `W≡1` past `L`,
`γ² = (∫ρ²)(1 + 2∫₀ᴸ(W²−1))`. (Heuristic limit, not stated in sources.)

**Inner problem [PINNED, §3.1]:** for fixed `(λ,p)`, minimizing `b` is the
strictly convex QP `Φ* = min_w wᵀDw s.t. Bw ≥ c`, where
`D = diag(λ_1 I_n,…,λ_R I_n)`, `B_{q,(r,j)} = λ_r p_{j−q}^(r)` for
`0 ≤ j−q < m` (else 0), `c_q = 1 − Σ_r λ_r Σ_{i:q+i≥n} p_i^(r)`, and
`b* = 1 + 2(Φ*/m − L)`. Dual: `Φ* = max_{y≥0} cᵀy − ¼ yᵀGy`, `G = BD⁻¹Bᵀ`;
KKT `2Dw = Bᵀy`, `y_q((Bw)_q − c_q) = 0`. Full problem in `(λ,p,w)` is
nonconvex (products `λ·p·w` in (1)).

**Certificate instance [PINNED]:** `R=8, m=32, L=4`, 129 covering inequalities,
`γ₀ = 0.943492590713545 < 0.9435`. Track B symmetric optimum at `m=128,L=6,R=8`:
`γ = 0.942837379248193` exact-certified (README). Floor `2√2/3 ≈ 0.9428090416`:
**[UNVERIFIED in scoped materials]** — forum claim + `1/m²` extrapolation
(README "Forum claims"); no proof of the floor is in the local files read.

## 2. Where symmetry is used in the proof [PINNED + DERIVED audit]

Proof objects: `H = mh`, block kernel `K_s^(r) = p_i^(r)/h` for
`ih ≤ s < (i+1)h` (0 else), `u_r = 1_A ∗ K^(r)`, `J = {0,…,N+H−2}`,
boundary weight `Q_r` on `J`: `w_j^(r)` on left blocks, **reflected `w_j^(r)`**
on right blocks (`jh ≤ N+H−2−n < (j+1)h`), `1` in the middle. Key steps:
energy `Σ_r λ_r‖u_r‖² ≤ 1 + a(k−1)/H`; covering claim
`Σ_r λ_r Σ_{s<H} K_s^(r) Q_r(x+s) ≥ 1` ∀x; Cauchy–Schwarz;
`Σ_r λ_r‖Q_r‖² = N + bH − 1`; combine, choose `H ≈ √(a/b)N^{3/4}`.

Symmetry audit — exactly two load-bearing uses:
1. **Right-endpoint covering case:** reflection `x = N−1−(qh+t)`, `s' = H−1−s`
   reduces right case to left case **using `K_s = K_{H−1−s}`, i.e. `p` symmetric**,
   plus `Q_r` defined by reflection.
2. **Factor 2 in `b`:** left and right boundary regions carry the *same* `w`,
   so their costs are equal and double.

Everything else is symmetry-free [DERIVED]: autocorrelation `C_r(d)` is even
and `Σ_d C_r(d) = 1` for any probability kernel (nonneg + mass 1 only);
energy bound, left covering case (convex combination of constraints `q,q+1`),
middle case, Cauchy–Schwarz, `H` choice use no symmetry.

## 3. What S014/E016 actually specify [PINNED, and it is thin]

S014: "exists a kernel pair `(K_L,K_R)`, `K_L ≠ reflected K_R`, and `ε>0` such
that the Hou–Zhao-type smoothing argument with asymmetric endpoint kernels
certifies `|A| ≤ √N + (2√2/3 − ε)N^{1/4}`…". E016: "exists an asymmetric
kernel pair `(K_left,K_right)` with covering inequalities certifying
`γ < 2√2/3 − ε`". S029 adds "left/right variables unidentified"; S160 mentions
a `τ=3/5` mixing weight. **No source defines `K_L,K_R`, the asymmetric covering
inequalities, or the asymmetric `a,b,γ`.** The pair notation is ambiguous
between (α) one asymmetric kernel seen from two endpoints, (β) two independent
endpoint kernel families. Formulation below is therefore [CHOICE], minimal one.

## 4. Minimal asymmetric extension [CHOICE, proof-shaped]

Drop exactly the two symmetry uses in §2 and nothing else. Data:
`m,L,R`, `λ_r ≥ 0`, `Σλ=1`; kernels `p^(r)` probability vectors (**no symmetry**);
**two** boundary vectors per `r`: `w^{L,(r)}, w^{R,(r)} ∈ ℝⁿ`, tail-extended by 1.
Write `p̃_i^(r) := p_{m−1−i}^(r)` (reflected kernel). Feasibility:

```
(1L)  Σ_r λ_r Σ_i p_i^(r)  w^{L,(r)}_{q+i} ≥ 1     0 ≤ q ≤ n
(1R)  Σ_r λ_r Σ_i p̃_i^(r)  w^{R,(r)}_{q+i} ≥ 1     0 ≤ q ≤ n
(2')  a := m Σ_r λ_r Σ_i (p_i^(r))²                                  (unchanged)
(3')  b := 1 + (1/m) Σ_r λ_r [ Σ_j ((w^{L,(r)}_j)² − 1) + Σ_j ((w^{R,(r)}_j)² − 1) ]
(4')  γ := √(ab),   require b > 0.
```
Here `K_L := (p^(r), w^{L,(r)})_r`, `K_R := (p̃^(r), w^{R,(r)})_r`; S014's
"`K_L ≠ reflected K_R`" becomes `p ≠ p̃` or `w^L ≠ w^R` at the system level.
(1R) is [DERIVED]: with `Q_r` = `w^{L}` on left blocks, reflected `w^{R}` on
right blocks, the right-endpoint computation of §2 verbatim yields covering
with kernel `p̃` in place of `p` (block indices `q+i`, same convex-combination
step; off-by-one conventions inherited from the pinned left case).
Then `Σ_r λ_r‖Q_r‖² = N + bH − 1` with `b` as in (3') [DERIVED: two regions,
costs no longer identified, factor 2 splits into sum], and the rest of the
proof is untouched. **Claimed asymmetric Lemma:** (1L)+(1R)+`b>0` ⟹
`F(N) ≤ √N + γN^{1/4} + O(1)`. Status: written-level derivation, **not
Lean-checked, not in any source** — this is the framework statement Phase 1
must certify before any certificate counts.

**Decoupling [DERIVED]:** for fixed `(λ,p)`, `w^L` and `w^R` optimize
independently: with `Φ(P) := min{Σ_r λ_r‖w^(r)‖² : covering (1) for kernels P}`
(the §3.1 QP value), `b* = 1 + (Φ(P) + Φ(P̃))/m − 2L`, vs symmetric
`b* = 1 + 2Φ(P)/m − 2L`. So asymmetry buys exactly the gap
`(2Φ(P) − Φ(P) − Φ(P̃))/m` at fixed `a` — a skewed `p` (mass toward large `i`,
i.e. toward the interior at the left end) cheapens (1L) and taxes (1R); whether
the sum beats the symmetric optimum at equal `a` is the whole question.
Inner problem stays two independent convex QPs (duals as in §1 with `p`, `p̃`).

**Reflection involution [DERIVED]:** `ι: (p, w^L, w^R, λ) ↦ (p̃, w^R, w^L, λ)`
preserves feasibility (swaps (1L)/(1R)), `a`, and `b`. Hence fixed-γ feasible
set is ι-invariant. But naive averaging `(cert + ι cert)/2` does **not**
obviously preserve (1L)/(1R): covering is bilinear in `(p,w)`, and the average
produces cross terms `p·w^R + p̃·w^L` not controlled by feasibility — so
symmetrization-by-averaging is **not** automatic; the exact obstruction (or a
repair, e.g. doubling to a reflection-invariant ensemble `R→2R` with weights
`λ/2`, which keeps `a,b` but leaves individual kernels asymmetric) is the
Phase 1B question. Note the doubled ensemble is *not* in the symmetric class,
so it does not by itself collapse the extension.

**Recovery check [DERIVED]:** `p = p̃`, `w^L = w^R = w` reproduces (1),(2),(3)
exactly, including factor 2. Extension is a strict superset of feasible
systems; `γ_asym^* ≤ γ_sym^*` at each `(m,L,R)` trivially.

## 5. Ambiguities / choices flagged

1. **(α) vs (β):** §4 is interpretation (α) — one kernel family, two endpoint
   boundary profiles. Interpretation (β) — independent left/right kernel
   families `(λ^L,p^{L})`, `(λ^R,p^{R})` with separate energies — is strictly
   larger, is *not* pinned by S014/E016, and does **not** follow by editing
   Theorem 2.1's proof (single `u_r` family + one Cauchy–Schwarz); it needs a
   new argument splitting `A` by region. Do not conflate. S160's `τ` mixing
   suggests some (β)-flavored variant was imagined; unspecified.
2. **Forum asymmetric claim [UNVERIFIED]:** README records an anonymous
   `0.9428096` via linear kernel `ρ(x)=2x`, `m=512`, resting on an unrefereed
   "two-sided extension", certificates on request. Consistent in shape with
   §4 (skewed kernel) but not evidence; note `ρ(x)=2x` gives continuum
   `a = ∫ρ² = 4/3`, so any gain must come through `b`.
3. **`λ_r > 0` vs `≥ 0`:** lemma allows 0 (discard pairs); `check_cert.py`
   asserts `> 0`. Checker convention, not framework.
4. **`m` parity:** lemma any `m ≥ 1`; Track B code parametrizes even `m`
   (half-vector mirroring). Asymmetric search need not mirror at all.
5. **Floor status:** `2√2/3` as symmetric-class floor is [UNVERIFIED] in scoped
   materials (§1). S014/E016's `γ < 2√2/3 − ε` target inherits this: beating
   the number is well-defined regardless; "where symmetric provably cannot"
   is not established by anything read here.
6. **`w` sign:** unrestricted reals in lemma and checker; optimal `w` from QP
   dual satisfies `2λ_r w^(r) = (Bᵀy)^(r) ≥ 0` componentwise when `λ_r>0`
   [DERIVED from KKT + `B,y ≥ 0`], so nonnegativity is free at optimum but
   must not be imposed in feasibility/certificate format without note.

## 6. Verdict

Framework pinned exactly; symmetry is load-bearing in exactly two places
(right covering case, factor 2 in `b`), both removable by the minimal
extension §4, whose proof is a written-level edit of Theorem 2.1 (uncertified).
S014/E016 do not define `(K_L,K_R)`; §4 is the minimal consistent reading,
with (β) flagged as a different, unpinned framework. Next: Phase 1B
symmetrization test on the ι-involution (bilinear cross terms are where
averaging can fail), then small-`m` asymmetric QP scan measuring
`γ_asym − 2√2/3` sign. Nothing here is a bound improvement.
