# Overnight front 3 — Erdős #30: owner-transversal + model-B certificate

**Verdict: no uniform ε, no δ, no coefficient improvement claimed.**
(A) Owner-transversal exact spec pinned; finite core Lean-checked
(`OwnerTransversal.lean`, exit 0, standard axioms, zero sorry);
naive finite transversal deficit **killed** by exact present-horn
examples. (B) Model-B certificate: exact verifier replayed
(9ab−8 = +4.377803e-5, exit 1 = valid, no win); new push rounds
below; container **not** dispensed; ML-DUAL open. ML/OWN=JCO remains
one gate. Labels: [Lean] [exact] [float] [written] [killed] [open].

## A1. Exact spec [written]

Profile class 𝒫, τ∈(0,1/(2√2)), L_τ/R_τ end clusters,
W_τ wrap values, Δ positive differences, v_N boxcar occupancy
moment, budget = 1−2√2/3 [inputs: wrap-ownership REPORT, PR #17].

**OT(τ,δ):** ∃τ,δ>0, ∀ large N, ∀ Sidon A∈𝒫_N:
  |W_τ ∖ Δ| ≥ δ√N   OR   v_N − budget ≥ δ.
By quadrant additivity η = d_N + (v_N − budget) and W2/W3
(d_N ≥ c(τ)·|W_τ∖Δ|/√N), OT ⟺ ML/OWN at spec strength [written,
inputs]. Value: owners are concrete short pairs; falsifier must
realise wrap-present density →1 at every fixed τ with v_N→budget.

## A2. Finite core [Lean, OwnerTransversal.lean]

Self-contained (Sidon difference form, wrapSet, posDiffs,
bulkTouchDiffs), toolchain v4.35.0-rc2, EXIT=0, axioms
propext/Classical.choice/Quot.sound only, 0 sorry (lean-verify.log):
- `owner_unique`: positive difference has ≤1 owner pair.
- `owner_sum_ne_of_diff_ne`: owners of distinct positive differences
  have distinct sums — present value ↦ owner sum is a transversal.
- `posDiffs_disjoint`: Δ⁺(L) ∩ Δ⁺(R) = ∅ for disjoint clusters.
- `two_mul_card_posDiffs_le`: 2|Δ⁺(S)| ≤ |S|² (sharp leading order:
  internal capacity of L_τ,R_τ sums to |W_τ| asymptotically, no margin).
- `present_le_internal_add_bulk`: under separation B < r−l and wrap
  bound u≤B on W, cross-cluster owners are impossible, so
  |W∩Δ⁺(A)| ≤ |Δ⁺(L)| + |Δ⁺(R)| + |bulkTouchDiffs|.
- `bulk_ge_present_sub_internal`: 2|present| − (|L|²+|R|²) ≤
  2|bulkTouchDiffs|. Pricing bulkTouchDiffs by bulk-V excess, or
  bounding present away from |L||R|, is the remaining gate [open].

## A3. Falsification [exact] — naive finite OT killed

`falsify_ot.py` (annealing, exact Sidon check per candidate;
`falsify_ot_results.json`). Present horn fully realised:
- N=200, k=14 (c=−0.038), w=3: present 9/9, owners internal 1 / bulk 8,
  d_N=0.321. A=[0,8,9,13,19,35,42,72,138,150,178,181,196,198].
- N=200, k=14, w=3: present 9/9, internal 3 / bulk 6, d_N=0.577.
- N=1000, k=25 (c=−1.178), w=4: present 16/16, internal 3 / bulk 13,
  d_N=1.153.
- N=3000, k=38 (c=−2.266), w=5: present 25/25, internal 9 / bulk 16,
  d_N=2.194.
So **no finite transversal deficit exists without the 𝒫/V pricing**:
missing can be exactly 0 at near-maximal k (N=200). Owners are
majority bulk-touching in every example, consistent with A2's sharp
internal capacity. The deficit, if any, is paid in d_N through
non-wrap missing differences / v_N — exactly OT's second horn.
Builder failure at larger N is not obstruction evidence.
(Greedy/BC controls in first run were invalid — midpoint-duplicate
bug / wrong BC encoding — discarded, not used.)

## B. Model-B certificate [exact replay + float push]

Replay: `verify_certificate.py certificate_best.json` (adversarial-
kernel, stdlib exact): m=256 L=6 R=2, both covers min slack 0 exact
q=0..1536, a=1.320061439694336, b=0.673373016122635,
γ=0.942811621223541, **9ab−8=+4.377803e-5, exit 1** — valid
certificate, floor not beaten, no coefficient claim.
New push rounds (`push_b2.py`/`push_b_results.json`) [float]:
- m256 seed eval L=6/8/10: γ=0.942811621215 / .621149 / .621149 —
  L-extension inert beyond 6 (tail weights already optimal-zero);
  9ab−8=+4.378e-5 throughout. R4 reflection-pair eval γ=.621158, inert.
- m128 L8 R2 opt: γ=0.942816790763, τ=+7.75e-6, nit=0 (seed optimal).
- m64 L6 R4 upsampled+perturbed: 0.943110413 → 0.942838167,
  τ=+2.91e-5, 9ab−8=+4.94e-4.
- m128 L6 R2 perturbed restart: 0.942966941 → 0.942816782,
  τ=+7.74e-6 — returns to seed basin, no escape.
No candidate below floor; best exact certificate unchanged
(+4.377803e-5). Adversary ledger: L/R enlargement and perturbation
leave no new dual constraint beyond seed basin — candidate-only.
Container-dispensed check: **no** — cuts/certificates remain
per-(m,L,R) scaffold; no container-free obstruction extracted;
candidate-only losses; ML-DUAL open. Win condition unchanged:
standalone rational data, both covers exact, 9ab<8, replayable
without optimizer.

## Residual / next flip lemma

OT's bulk horn: prove bulkTouchDiffs at scale τ forces v_N−budget≥δ
(short bulk pairs ⇒ occupancy variance excess), uniformly in 𝒫 —
or construct 𝒫 family with present density→1 and v_N→budget
(kills ML/OWN). Finite core A2 + kill A3 say the mechanism must use
profile density, not owner counting alone. Model-B: same gate priced
as 9ab<8; best exact remains +4.38e-5 above the floor.
No Palomar/upstream/external/new repos. PR #17 not merged.
