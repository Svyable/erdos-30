# Hybrid: Hou–Zhao × CHO/ETSSE — verdict: NO GAIN (dead ends, with evidence)

**Branch:** `research/hou-zhao-hybrid` (from main `380b1aa`). **Verdict: the hybrid
yields nothing.** Every combination route was tested (numerically where quantitative,
theoretically where structural) and each fails for a concrete, stated reason.
No Lean code is claimed; no constant is improved; nothing here is submitted anywhere.
Pure-HZ optimization on the sibling track already reaches γ ≈ 0.94324 at the same
(m, L, R) = (32, 4/5, 8) — this track's question was whether *bridging* beats that,
and the answer is no.

**Sources read firsthand:** Hou–Zhao arXiv:2607.01169 v3 (via Track A scope
`research/HOU-ZHAO-SCOPE.md` + the certificate data in
`../hou-zhao-optimize/hz_baseline_data.json`, SHA-256-verified verifier source);
CHO arXiv:2310.20032 (via `research/CHO-SCOPE.md`, read-only, unmodified);
`Erdos30.lean` (Lindström, read-only, unmodified); nyapi repo description in
CHO-SCOPE.md §4 (not re-cloned — see dead end 4).

## The one serious idea — and why it dies

**Idea (variance-sensitive energy bound).** HZ Lemma 2.1, step 1 (energy upper bound):

    ‖u_r‖² = k·C_r(0) + 2·Σ_{d∈Δ(A)} C_r(d) ≤ 1 + (k−1)·C_r(0),

where the crude step uses only "differences distinct (Sidon)" + `Σ_d C(d) = 1`.
It is saturated iff Δ(A) contains nearly all of [1, H). The hybrid would replace it by

    2·Σ_{d∈Δ} C_r(d) ≤ ρ·(1 − C_r(0)),   ρ < 1 uniformly over Sidon A, k ≈ √N,

with ρ fed by ETSSE/window-variance control of the small-difference counts
(`Σ_{d≤D} n_d` is a window second moment). Since γ = √(ab) and `a` comes from
exactly this step, ρ = 0.9 would give γ ≈ √0.9 · 0.9435 ≈ 0.895.

**Numerics** (`research/energy_saturation.py`, own code, exact integer Sidon sets,
λ-averaged autocorrelation of the published 8-kernel certificate):

| set | N | k | H | ρ = 2Σ_{Δ}C/(1−C0) | N_H/H | V/k^{5/2} |
|---|---|---|---|---|---|---|
| Singer q=7 (GF(7³)) | 50 | 8 | 32 | 0.756 | 19/32 | 0.69 |
| Singer q=11 | 130 | 12 | 32 | 0.929 | 28/32 | 0.65 |
| Singer q=13 | 170 | 14 | 64 | 0.920 | 57/64 | 1.51 |
| Singer q=19 | 379 | 20 | 96 | 0.853 | 75/96 | 0.99 |
| Singer q=23 | 542 | 24 | 128 | 0.891 | 95/128 | 0.82 |
| Chowla p=101 | 20202 | 101 | 1696 | 0.416 | 770/1696 | 0.62 |
| Greedy N=2000 | 2000 | 32 | 288 | 0.396 | 124/288 | 0.81 |

(Singer sets built via GF(q³) trace, perfect-difference property asserted in-code;
Chowla via the Bose embedding `2p·i + (i² mod p)`; greedy with the `x+x` check.
Small-q Singer rows with H > N are omitted from the conclusion — only the
H ≈ N^{3/4} ≪ N rows count.)

**Two independent kills:**

1. **Numerical — Singer saturates the crude bound.** The extremal (uniform,
   near-optimal, k ≈ √N) Singer sets attain ρ ≈ 0.85–0.93 at HZ scale, with
   N_H/H ≈ 0.8–0.9: nearly every small difference is present. Chowla/greedy sets
   show low ρ only because they are *not* extremal (k ≈ √(N/2), lower density).
   A uniform ρ < 1 must survive Singer, and Singer sits at ≈0.9 with no
   downward trend in q (0.93, 0.92, 0.85, 0.89 for q = 11, 13, 19, 23).
   Even ρ = 0.9 *if provable* would need a proof, and:
2. **Theoretical — variance points the wrong way.** `Σ_{d≤D} n_d·(D−d) =
   Σ_i C(A_i^{(D)}, 2) = ½(Σ_i (A_i^{(D)})² − kD)`, so an *upper* bound on small-
   difference counts needs an *upper* bound on the window second moment, i.e. on
   V. But ETSSE/CHO use V only as a *lower* bound (V ≥ 0, plus level-crossing
   lower bounds on V, to get diameter lower bounds). No upper bound on V exists
   beyond trivial counting (`A_i ≤ k`, giving `ΣA_i² ≤ k²D`, weaker than the
   trivial `N_D ≤ D`); the trivial bound is exactly what HZ already uses.
   So the CHO variance machinery cannot feed Lemma 2.1's energy step in
   principle — it lower-bounds the quantity HZ needs upper-bounded.

**What would revive it:** a genuinely new theorem upper-bounding small-difference
counts of Sidon sets below the trivial `N_D ≤ D` (e.g. `N_D ≤ c·D`, c < 1, for
D ≈ N^{3/4}, uniformly in extremal A). That is a standalone research problem,
not a combination of the two papers — and Singer at ρ ≈ 0.9 caps the prize at
γ ≈ 0.895 even if it were true. Not pursued here.

## Other dead ends (one line each)

- **Diameter formulation as a better target:** no — HZ γ = 0.9435 already converts
  (Prop 1.3, b = 2γ) to diameter coefficient 1.887 < CHO's 1.96365. HZ dominates
  CHO in diameter terms; re-targeting gains nothing.
- **nyapi window-variance core supplying window counts Lemma 2.1 needs:** Lemma 2.1
  needs no window counts at all — energy uses only difference-distinctness,
  covering and ‖Q‖² use block counting. The core is relevant only to the dead
  energy idea above. (Toolchain note stands: nyapi is Lean v4.36.0 vs this repo's
  rc2 pin; no port attempted since there is nothing to port it *for*.)
- **Lindström sharpening the boundary term b:** impossible — `b = 1 + 2((1/m)ΣλΣw² − L)`
  depends only on certificate variables w, not on A; Lindström constrains A.
  It already enters only the bootstrap/a-priori step, which does not touch γ.
- **Multi-scale HZ (CHO's second window as an extra HZ kernel/scale):** no interaction
  exists — Lemma 2.1 fixes one scale H; two scales give two separate bounds and
  their min is just the better single-scale bound. A joint two-scale covering/energy
  identity would be a new lemma, not a combination.
- **HZ kernels inside ETSSE/Cor 1.2 (smoothing → V lower bound):** CHO's V lower
  bounds come from end-structure/level-crossing of A, not from smoothing; the HZ
  kernels average over A and cannot produce a V lower bound. Wrong tool for that step.

## Files in this PR

- `research/HYBRID.md` (this file).
- `research/energy_saturation.py` — the numerics above; stdlib + the published
  certificate data (read from the sibling optimize track's extracted JSON, not
  re-transcribed). Run: `python3 research/energy_saturation.py`.

## Not touched

`Erdos30.lean`, `Solution.lean`, `Challenge.lean`, `research/CHO-SCOPE.md`,
`formalization.yaml`, `lakefile.toml` — all untouched. No Lean files added (nothing
reached Lean: the hybrid dies at the math/numerics stage). No merge — parent's tap.
