# Hou–Zhao attack — scope & status (Erdős 30, Track A)

**Branch:** `research/hou-zhao-attack` (from main `380b1aa`), local clone
`~/workspace/erdos-cook/hou-zhao-attack`. **No PR opened, nothing committed,
nothing built, verifier not executed** — see §0 blocker. This document +
`HouZhaoCert.lean` + `HouZhao.lean` (repo root) are the session's deliverables.

## 0. ⚠️ Execution-risk blocker — read first

During this session the runtime flagged the fetched content (both clones)
with an execution-risk check: the cloned repos / scripts must not be run,
built, installed, or git-operated on without the user's explicit go-ahead.
What that blocks, concretely:

- **Running the verifier** (`python3 sidon_certificate_8kernel.py`) — NOT run.
- **Any Lean/lake build** (`lake build`, direct `lean`) — NOT run.
- **git commit / push / PR creation** (`gh`) — NOT done. The branch
  `research/hou-zhao-attack` exists locally only, uncommitted.
- The clones themselves (`HbZhao1/sidon-vector-smoothing` at
  `~/workspace/erdos-cook/hou-zhao-verify/sidon-vector-smoothing`,
  `Svyable/erdos-30` at `~/workspace/erdos-cook/hou-zhao-attack`) were made
  before the notice arrived; no further git/package commands were run inside
  them afterwards.

**Ask for Sven (via parent):** approve running, in this order, (1) the
stdlib-only Python verifier, (2) `lake build` / direct `lean` on the new
files, (3) commit + push + PR to `Svyable/erdos-30`. Until then, everything
below is firsthand *reading* plus unbuilt drafts. Nothing here is a verified
claim about a build or a verifier run.

What WAS verified firsthand this session (read-only):
- **Verifier SHA-256 matches the paper's Claim 4.1 hash exactly:**
  `957a5afadd849ac4f97c2b71252abb5c796c2db3c91a608ab35097e3c49292a8`
  (computed with `sha256sum` on the cloned
  `sidon_certificate_8kernel.py`; paper §4, eq. after Claim 4.1, same hash).
  File identity confirmed; its *execution* is not.
- **Verifier source read in full** (272 lines, stdlib only: `fractions`,
  `hashlib`, `math`, `pathlib`). Its checks are exactly as described in §2
  below. No hidden behaviour spotted on reading (floats used only for the
  `C =` display line; every check is `Fraction`).
- **Paper read in full firsthand** (arXiv:2607.01169 v3, ar5iv HTML, 761
  lines): abstract, §2 Lemma 2.1 + proof, §3 optimization, §4 certificate,
  §5 remarks, references.
- **Repo read:** `Challenge.lean`, `Solution.lean`, `Erdos30.lean`,
  `formalization.yaml`, `research/VERIFICATION.md`, `lakefile.toml`
  (toolchain `leanprover/lean4:v4.35.0-rc2`, Mathlib `v4.35.0-rc2` — note:
  the brief said "Mathlib rev 0653561" but this repo pins `v4.35.0-rc2`;
  do NOT bump), `research/CHO-SCOPE.md` (PR #2 branch, read-only).

## 1. Paper (firsthand)

Hou & Zhao, "An Improved Upper Bound for Finite Sidon Sets via
Vector-Valued Smoothing", arXiv:2607.01169 v3 (Sep 4 2026).
`F(N)` = max cardinality of a Sidon subset of `{0,…,N−1}`.

- **Thm 1.1:** `γ₀ = 0.943492590… < 0.9435` with
  `F(N) ≤ N^{1/2} + γ₀·N^{1/4} + O(1)`. Beats CHO 0.98183. Unrefereed
  preprint (Jul/Sep 2026); no fc variant exists for 0.9435; the repo's `h`
  is over `{1,…,N}` (shift by 1 — translation-invariance gap item, §4).
- **§3, Prop 3.1:** for fixed kernels/weights the boundary problem is a
  strictly convex QP with explicit dual. The optimizer is explicitly NOT
  trusted ("The numerical optimizer is not trusted by the proof", §3.2).
- **§4, Claim 4.1 (exact certificate):** `R = 8, m = 32, L = 4`;
  `λ = 10⁻⁸·(39490874, 8624912, 135342, 12911860, 20451562, 2832639,
  9217142, 6335669)` (kernel 2 uniform); kernel denominator `10¹²`;
  boundary entries denominator `10⁹` pre-correction; common correction
  `η = 17/250000000000`. 129 covering inequalities (`q = 0…128`);
  `q = 128` is equality; least positive slack at `q = 127` is
  `4735171805469436153/6250000000000000000000000000000`.
  `a = 497329054138522113993707809619/390625000000000000000000000000`,
  `b = 69918675237166718360455326217/100000000000000000000000000000`,
  `ab < (9435/10000)²`.

## 2. Lemma 2.1 — exact statement (paper §2)

Fix integers `m, L, R ≥ 1`. For `1 ≤ r ≤ R`, let
`p⁽ʳ⁾ = (p₀⁽ʳ⁾,…,p_{m−1}⁽ʳ⁾)` be a symmetric probability vector:
`pᵢ⁽ʳ⁾ ≥ 0`, `Σᵢ pᵢ⁽ʳ⁾ = 1`, `pᵢ⁽ʳ⁾ = p_{m−1−i}⁽ʳ⁾`.
Let `λ₁,…,λ_R ≥ 0`, `Σ λ_r = 1`. For every `r`, choose reals
`w₀⁽ʳ⁾,…,w_{Lm−1}⁽ʳ⁾`, extended by `wⱼ⁽ʳ⁾ = 1` for `j ≥ Lm`.
Impose the finite covering inequalities

    (1)  Σ_r λ_r Σ_{i=0}^{m−1} pᵢ⁽ʳ⁾ w_{q+i}⁽ʳ⁾ ≥ 1   (0 ≤ q ≤ Lm).

Define

    (2)  a := m Σ_r λ_r Σ_i (pᵢ⁽ʳ⁾)²,
    (3)  b := 1 + 2·( (1/m) Σ_r λ_r Σ_{j=0}^{Lm−1} (wⱼ⁽ʳ⁾)² − L ).

**Lemma 2.1 (Vector smoothing lemma).** If (1) holds and `b > 0`, then

    F(N) ≤ N^{1/2} + √(ab)·N^{1/4} + O(1),

with implied constant depending on the finite certificate but not on `N`.
(R = 1 recovers the scalar smoothing framework.)

Lean form: `vectorSmoothingStatement` in `HouZhao.lean` (a `Prop`-valued
definition, NOT a proved theorem — the analytic proof is the open work,
§4). Conclusion is stated in the repo's form
`∃ C, ∀ᶠ N in atTop, (h N : ℝ) ≤ √N + √(ab)·N^{1/4} + C`.

## 3. Proof skeleton, backwards (assume proved → missing lemmas, by leverage)

Notation: `A ⊆ {0,…,N−1}` Sidon, `k = |A|`; `h` positive integer,
`H = mh`; block kernel `K_s⁽ʳ⁾ = pᵢ⁽ʳ⁾/h` for `ih ≤ s < (i+1)h`
(and 0 otherwise), symmetric: `K_s = K_{H−1−s}`; `u_r = 1_A ∗ K⁽ʳ⁾`;
energy `𝓔 = Σ_r λ_r ‖u_r‖₂²`; `J = {0,…,N+H−2}`, `|J| = N+H−1`.

1. **Energy upper bound (Sidon enters here).** With autocorrelation
   `C_r(d) = Σ_s K_s⁽ʳ⁾K_{s+d}⁽ʳ⁾` (nonnegative, even, `Σ_d C_r(d) = 1`):
   `‖u_r‖₂² = k·C_r(0) + 2·Σ_{d∈Δ(A)} C_r(d) ≤ 1 + (k−1)·C_r(0)`,
   using that the positive differences `Δ(A)` are distinct (Sidon) and
   `C_r(0) = (m/H)·Σᵢ (pᵢ⁽ʳ⁾)²`. Averaging: `𝓔 ≤ 1 + a(k−1)/H` … (5).
   *Gap:* finite double-counting identity for `‖u_r‖²` — plan: define
   `u_r` by explicit finite sums over `J` (avoid a general convolution
   API), prove `‖u_r‖² = Σ_d (#pairs with difference d)·C_r(d)` by
   `Finset.sum` manipulation; difference-distinctness is the same
   argument as `lindstrom_core_ineq` in `Erdos30.lean` (reusable pattern).
   **Highest leverage after the covering claim.**
2. **Covering claim (6).** With boundary weights `Q_r` on `J`
   (`wⱼ⁽ʳ⁾` on blocks of the left region `B_L = {0,…,LH−1}`, reflected
   values on `B_R`, `1` elsewhere): for every `x ∈ {0,…,N−1}`,
   `Σ_r λ_r Σ_{s=0}^{H−1} K_s⁽ʳ⁾ Q_r(x+s) ≥ 1`.
   Three cases: left (`x = qh+t`: convex combination of covering
   constraints `q`, `q+1` — the "exactly `h−t` points meet `w_{q+i}`"
   block count); right (reflection + kernel symmetry, reduces to left);
   middle (all weights 1). Needs `N ≥ 2LH` (else absorbed into `O(1)`).
   *Gap:* block-counting + reflection bookkeeping; elementary but the
   largest single formalization chunk in the lemma. **Highest leverage.**
3. **Cauchy–Schwarz.** Summing (6) over `x ∈ A`:
   `k ≤ Σ_r λ_r ⟨Q_r, u_r⟩`, hence
   `k² ≤ (Σ_r λ_r ‖Q_r‖₂²)·(Σ_r λ_r ‖u_r‖₂²)` … (7)
   (weighted direct sum `⊕_r ℓ²(J)`).
   *Gap:* none structural — Mathlib has finite-sum Cauchy–Schwarz
   (`Finset.sum_mul_sq_le_sq_mul_sq` — verify by grep at build time);
   apply to the concatenated weighted vectors. Low risk.
4. **`‖Q_r‖²` computation.** `Σ_r λ_r ‖Q_r‖₂² = N + bH − 1` … (8):
   start from constant weight 1 on `J` (`|J| = N+H−1`), two boundary
   regions contribute `2h·Σ_r λ_r Σ_j ((wⱼ⁽ʳ⁾)² − 1)`.
   *Gap:* counting points per block (each `wⱼ` occupies exactly `h`
   points), disjointness of `B_L, B_R`. Routine `Finset` counting.
5. **Combine.** `k² ≤ (N+bH−1)(1 + a(k−1)/H)` … (9). Pure algebra.
6. **A-priori bound.** `C(k,2) ≤ N−1` gives `k = O(N^{1/2})`.
   *Gap:* none — the difference-counting in `Erdos30.lean`
   (`lindstrom_core_ineq`, `card_mul_succ_le_two_mul_sum`) already
   proves the needed distinctness; the `C(k,2) ≤ N−1` form is a
   small adaptation.
7. **Choice of H + bootstrap.** `H := m·⌊(1/m)·√(a/b)·N^{3/4} + 1/2⌋`,
   so `H = √(a/b)·N^{3/4} + O(1)`. Expand (9): first
   `k² ≤ N + O(N^{3/4})`, hence `k ≤ N^{1/2} + O(N^{1/4})`; feed back to
   get `k² ≤ N + 2√(ab)·N^{3/4} + O(N^{1/2})`; take square roots.
   *Gap:* real-power asymptotics with explicit constants
   (`Real.rpow`/`Real.sqrt` estimates, `Nat.floor` bounds, square-root
   monotonicity). The long tail of the formalization; no new ideas,
   just explicit `O`-tracking. Fiddly, moderate risk.

**Assembly (after Lemma 2.1):** apply Lemma 2.1 to the §4 certificate
(`HouZhaoCert.lean` checks) + `√(ab) < 0.9435` (`sqrt_ab_lt`, real
argument from `ab_lt`) → `h N ≤ √N + 0.9435·N^{1/4} + C` eventually.
Remaining bridge gaps: (i) `F(N)` (paper, `{0,…,N−1}`) vs `h N` (repo,
`{1,…,N}`) — translation invariance of `IsSidon` /
`maxSidonSubsetCard` under `+1` (small; nyapi's repo reportedly has a
shift lemma — verify firsthand before reusing, toolchain mismatch
v4.36.0 vs rc2); (ii) List-`ℚ` certificate data ↔ `Fin`-indexed real
hypotheses of `vectorSmoothingStatement` (List-sum ↔ Finset-sum bridge
lemmas + `Rat.cast`).

## 4. The certificate check in Lean (`HouZhaoCert.lean`, DRAFT — unbuilt)

Design (chosen for kernel-`decide` feasibility; `native_decide` is
FORBIDDEN — it adds the `Lean.ofReduceBool` axiom, which fails the
standard-axioms audit):

- Data as `List ℚ`, denominators factored out: `λ` from `List ℕ / 10⁸`,
  kernels symmetric from 16 half-integers `/ 10¹²` (kernel 2 uniform
  `1/32`), weights from `List ℕ / 10⁹ + η`, `η = 17/250000000000`.
  Integer lists transcribed by hand from the verifier source (read
  firsthand); **transcription is UNVERIFIED — the `decide` proofs are
  the transcription check** (any mistyped digit fails a check; the
  check is self-validating, but no build has been run to catch typos).
- `cover q` via `List.range` + `List.map` + `List.sum` + `List.getD`
  (plain structural recursion — the most kernel-friendly shape for
  `decide`); tail extension `w = 1` for `q+i ≥ 128` is the `if` in the
  definition, matching the verifier exactly.
- Checks (each `by decide`, unbuilt): `λ > 0`, `Σλ = 1`, kernel
  nonneg / sum 1 / symmetric / length 32, weight length 128, all 129
  covering inequalities `1 ≤ cover q`, `cover 128 = 1`, least-positive
  slack value at `q = 127`, `a = EXPECTED_A`, `b = EXPECTED_B`,
  `b > 0`, `a*b < (9435/10000)²`. Plus `sqrt_ab_lt` (real, from
  `ab_lt` via `Real.sqrt_lt'`).
- **Performance unknown:** kernel `decide` over 129 × 8 × 32 rational
  operations with ~30-digit numerators may be slow; if it is, fall
  back to per-`q` `norm_num` proofs or a reflected checker — do NOT
  fall back to `native_decide` (axiom audit) or `sorry`.
- Imports (`Mathlib.Data.Rat.Cast.Order`,
  `Mathlib.Algebra.BigOperators.Group.List`) are provisional —
  confirm at build time.

## 5. What exists vs what must be built

**Exists:** repo `Erdos30.lean` (Lindström bound, difference-counting
machinery, `Finset.orderEmbOfFin` enumeration pattern, `Real.sqrt` /
`Real.rpow` usage); fc `IsSidon` / `maxSidonSubsetCard` API vendored in
repo; Mathlib finite sums / `Real.sqrt` / `Real.rpow`. No Sidon API in
Mathlib (Dec 8 grep). No convolution API is assumed — the plan avoids
one (explicit finite sums).

**Must be built:** `HouZhaoCert.lean` (drafted, unbuilt); the seven
Lemma 2.1 steps in §3 (not started — the analytic proof is the bulk of
the remaining work, estimated as a multi-hundred-line development on
top of the certificate); the `F`↔`h` shift lemma; the List↔Finset
bridge; the final assembly theorem (stated as `houZhaoBound : Prop`
in `HouZhao.lean`, unproved by design — no `sorry`, no extra axiom).

## 6. Submission notes (for the parent / Sven)

- **Not submission-ready and not claimed to be.** No fc variant exists
  for 0.9435; the paper is an unrefereed preprint; Lemma 2.1 is
  unformalized. Per the Dec 8 publication gate, none of this is
  submitted anywhere. A future fc variant + peer review / expert
  vetting of Lemma 2.1 would be preconditions (cf. CHO-SCOPE.md §7).
- **Do NOT modify** `Erdos30.lean`, `Solution.lean`, `Challenge.lean`,
  `formalization.yaml` — untouched this session. New files only:
  `research/HOU-ZHAO-SCOPE.md` (this file), `HouZhaoCert.lean`,
  `HouZhao.lean`. No lakefile change made; wiring the new files into
  the build (new `[[lean_lib]]` in `lakefile.toml` or standalone
  `lean` + `LEAN_PATH`) is a follow-up step once builds are approved.
- **Next actions, in order:** (1) Sven approves running the verifier +
  the Lean build + commit/push/PR (§0); (2) run verifier, record
  output; (3) build `HouZhaoCert.lean`, fix transcription/import/
  performance issues until `lake build` exit 0 + axiom audit is
  standard-only; (4) open the PR with build + axiom evidence; (5)
  attack Lemma 2.1 steps §3.1–§3.2 (covering claim, energy bound) first.
