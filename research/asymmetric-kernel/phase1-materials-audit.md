# Phase 1C materials/evidence audit — asymmetric-kernel Erdős #30

Date: 2026-12-10. Scope inspected (read-only; no LP/QP/verifier/Lean run):
`~/workspace/erdos-cook/erdos-30/`, `~/workspace/erdos-cook/hou-zhao-attack/`,
`~/workspace/bridges-1000/BRIDGES-1000.csv`, `~/workspace/bridges-1000/SYNTHESIS.md`.
Labels: exact-certified / float / written-unbuilt / unverified-claim kept distinct.

**Flagged-content note:** `hou-zhao-attack/research/HOU-ZHAO-SCOPE.md` §0 records an
execution-risk flag on the clones (no running verifier/builds/git without Sven's
go-ahead). This audit only read files. Note the flag text is partly stale:
`HouZhaoCert.lean` header says the stdlib verifier *was* run Dec 9/10. No action taken.

## 1. S014 / E016 exact statements (BRIDGES-1000.csv)

- **S014** (leverage 10, status `candidate`, cheap test `not-run`):
  > "EXACT: Asymmetric-kernel framework change: exists a kernel pair (K_L,K_R),
  > K_L not equal reflected K_R, and eps>0 such that the Hou-Zhao-type smoothing
  > argument with asymmetric endpoint kernels certifies
  > |A|<=sqrt(N)+(2sqrt2/3-eps)N^(1/4) for all large N and Sidon A; symmetric
  > floor 2sqrt2/3 does not apply because left/right endpoint profiles are not
  > mirror images in the extremal mechanism."
  Hypotheses cross: "Hou-Zhao Lemma 2.1 framework; symmetric floor 2sqrt2/3".
  Remaining: "asymmetric smoothing lemma; exact certificate with eps>0".
- **E016** (leverage 9, status `survivor`):
  > "Framework-change lemma: exists an asymmetric kernel pair (K_left,K_right)
  > with covering inequalities certifying gamma < 2sqrt2/3 - eps for fixed eps>0,
  > where symmetric kernels cannot go below 2sqrt2/3"
  Cheap-test result is arithmetic only: "gamma Track-B 0.942837379248193 - floor
  = 2.834e-05 >0, so kernel tuning alone cannot cross floor".
  Remaining: "asymmetric covering certificate; Lean checker (Rat decide issue);
  Track-A build".
- `SYNTHESIS.md` (Recommendation) restates S014/E016 as the top next attack and
  proposes: (1) small asymmetric LP/kernel search, sign of γ_asym − 2√2/3;
  (2) if negative, covering certificate + Lemma-2.1-style statement;
  (3) if floor persists, exact obstruction redirecting to ML/OWN.
  It also asserts symmetric kernels "provably cannot cross" / "floor exact" —
  **no such proof exists in the inspected materials** (see §4). CSV statuses
  predate later verdicts per SYNTHESIS boundaries; S014/E016 rows themselves
  carry `step_transition=pending-step-matrix`.

**Gap:** neither row defines K_L/K_R (one kernel used at both ends? independent
pair? shared λ? separate boundary vectors w^L, w^R? what are a, b?). The
"asymmetric smoothing lemma" is explicitly still to be stated/proved. Any
Phase-2 numerics before that definition is pinned risks optimizing a model
that does not imply the Sidon bound (see §5).

## 2. The original inequality (what exact verification must check)

Hou–Zhao Lemma 2.1 as transcribed in
`hou-zhao-attack/research/HOU-ZHAO-SCOPE.md` §2 and stated as a `Prop`
(`vectorSmoothingStatement`, **unproved**) in `hou-zhao-attack/HouZhao.lean:43-64`:
integers m,L,R ≥ 1; symmetric probability kernels p⁽ʳ⁾ on m bins
(p_i ≥ 0, Σp_i = 1, p_i = p_{m−1−i}); λ_r ≥ 0, Σλ_r = 1; boundary vectors
w⁽ʳ⁾ of length Lm, extended by w_j = 1 for j ≥ Lm; covering

  (1)  Σ_r λ_r Σ_{i=0}^{m−1} p_i⁽ʳ⁾ w_{q+i}⁽ʳ⁾ ≥ 1   (0 ≤ q ≤ Lm),

  a := m Σ_r λ_r Σ_i (p_i⁽ʳ⁾)²,
  b := 1 + 2·((1/m) Σ_r λ_r Σ_{j<Lm} (w_j⁽ʳ⁾)² − L).

If (1) holds and b > 0 then F(N) ≤ N^{1/2} + √(ab)·N^{1/4} + O(1).
Symmetry is used in the proof skeleton (HOU-ZHAO-SCOPE §3.2): the right-end
covering claim is reduced to the left by reflection + kernel symmetry, and the
factor 2 in b is the two mirror boundary regions. The energy step (§3.1) uses
only autocorrelation C_r(0) = (m/H)Σ(p_i)², which does not need symmetry.

**Exact floor comparison:** γ < 2√2/3 ⟺ γ² = ab < 8/9 (for a,b > 0). So an
exact rational certificate beating the floor must verify, in integers/Fractions:
normalizations, nonnegativity, every covering inequality on **both** ends under
whatever two-sided definition Phase 1 pins, b > 0, and `a*b < 8/9` exactly —
no floating point, and no rational "bound" intermediary needed.

## 3. Track A / Track B certificates and exact values

### Track A (Hou–Zhao baseline, R=8, m=32, L=4)
- γ₀ = 0.943492590713545 < 0.9435; 129 covering inequalities (q=0..128),
  q=128 equality, least positive slack at q=127:
  `4735171805469436153/6250000000000000000000000000000`.
- λ = 10⁻⁸·(39490874, 8624912, 135342, 12911860, 20451562, 2832639, 9217142,
  6335669); kernel denominator 10¹² (kernel 2 uniform 1/32); boundary
  denominator 10⁹ pre-correction; η = 17/250000000000.
- a = 497329054138522113993707809619/390625000000000000000000000000,
  b = 69918675237166718360455326217/100000000000000000000000000000,
  ab < (9435/10000)².
- Data: `erdos-30/research/hou-zhao-optimize/search/hz_baseline_data.json`
  (integer tables extracted from upstream verifier; SHA-256 of that file
  `957a5afadd849ac4f97c2b71252abb5c796c2db3c91a608ab35097e3c49292a8`, matching
  paper Claim 4.1). Upstream repo not vendored.
- Lean: `hou-zhao-attack/HouZhaoCert.lean` (392 lines, header: DRAFT, UNBUILT;
  simp+norm_num+interval_cases, no native_decide — Rat decide impossible in
  Lean 4.35.0-rc2) transcribes the same data and states covering/a_eq/b_eq/
  ab_lt/sqrt_ab_lt. `HouZhao.lean`: Lemma 2.1 and assembly are `Prop`s only.
  Branch `research/hou-zhao-attack` @ `036f539`. **Nothing Lean-checked here.**

### Track B (symmetric joint optimization, exact rational certs)
`erdos-30/research/hou-zhao-optimize/` (README + `certs/` + `search/`).
Canonical cert schema: `{R,m,L, lambda_den=10^8, lambda[R], kernel_den=10^12,
kernels[R][m], weight_den=10^12, weights[R][Lm], bound:[num,den]}`.

| cert | γ exact (README) | bound field | float γ (note field) |
|---|---|---|---|
| cert_m32_L5_R8.json | 0.943242218836021 | 94325/100000 | 0.943242218823 |
| cert_m48_L6_R8.json | 0.943005439704227 | 94301/100000 | 0.943005439688 |
| cert_m64_L6_R8.json | 0.942920636453995 | 94293/100000 | 0.942920636438 |
| cert_m96_L6_R8.json | 0.942859147075093 | 94287/100000 | 0.942859147059 |
| cert_m128_L6_R8.json | 0.942837379248193 | 94284/100000 | 0.942837379232 |

Best: γ = 0.942837379248193 (m=128, L=6, R=8), which exceeds the floor
2√2/3 = 0.9428090415820635 by 2.8338e-05. Float search results for all stages
in `search/results/*.json` (γ from 0.9432422635309561 at m=32,L=4 down to
0.9428373792316638 at m=128); R>8 and L>6 gains ≤1e-8/≤1e-10 (README).

## 4. Symmetric floor: assumptions and evidence status

- **No proof of the 2√2/3 floor in the inspected materials.** Track-B README:
  γ(m) − 2√2/3 ∝ 1/m² empirically (gaps 4.33e-4, 1.96e-4, 1.12e-4 at
  m=32,48,64), "consistent with the 2√2/3 floor claimed (unrefereed) for this
  framework on the Erdős #30 forum"; the claimed floor "is used here only as
  an extrapolation guide, not as a result."
- SYNTHESIS/E016 assert the floor as exact/provable — stronger than the
  underlying materials support. Phase 1 must not cite SYNTHESIS for this.
- Asymmetric prior claims (both **unverified, no certificate in materials**):
  README forum note — linear kernel ρ(x)=2x, m=512, L=8, γ≈0.9428096 via an
  unrefereed "two-sided extension" of Theorem 2.1, certificates "available on
  request", explicitly out of Track-B scope; CHO-SCOPE.md §7 pointer —
  "0.9428 via asymmetric kernels, framework's limit claimed 2√2/3", not read
  firsthand. Note 0.9428096 > 2√2/3 = 0.94280904…: even that claim does not
  beat the floor, it approaches it from above.

## 5. Asymmetric definitions / LP code: what exists

- **No asymmetric kernel definition anywhere in code.** Every kernel
  parametrization enforces symmetry: `optimize.py` `symmetric_from_half`,
  `half_softmax`, `kernel_from_half_softmax`, `mode_kernel` (explicit
  `0.5*(p+p[::-1])`); `gradqp.py`/`fastqp.py` `pack_free`/`unpack_free`
  (half-logits, mirrored); `rationalize.py` `round_kernel` (rounds half,
  mirrors); `check_cert.py` asserts `p == list(reversed(p))`;
  `HouZhaoCert.lean` `symKernel` (half ++ reverse); `HouZhao.lean` hypothesis
  `∀ i, p r i = p r i.rev`.
- **No LP code at all** (no linprog/pulp/cvxpy in either tree). The existing
  numerics are: inner boundary QP via dual NNLS (`scipy.optimize.nnls`) +
  outer L-BFGS-B over softmax logits with analytic gradient. SYNTHESIS's
  "small asymmetric LP" would be new code, and strictly the fixed-γ problem
  is not an LP as-is: covering is bilinear in (λ,p,w) jointly and a,b are
  quadratic; it becomes LP/QP only after fixing some blocks (e.g. fix λ,p →
  boundary QP, which is exactly the existing inner solver).

## 6. Reusable for Phase 2 (contingent) — with the symmetry seam marked

Reusable essentially unchanged (core math does not assume p symmetric):
- `search/optimize.py:solve_boundary` — inner QP: builds banded A, c from
  arbitrary kernels; dual NNLS; returns γ,a,b,w,slack. (One-sided covering
  only — see warning below.)
- `search/gradqp.py:solve_with_grad` core — banded B_r, tails, G, NNLS dual,
  envelope-theorem dΦ/dλ, dΦ/dp (full length-m gradient already computed).
  Only the final chain rule assumes half-mirroring: replace half-softmax
  Jacobian with full m-logit softmax Jacobian (dγ/dp already available).
- `search/fastqp.py` — vectorized variant of the same inner solve.
- `search/rationalize.py:round_lambda`, `eta_repair` — exact rounding of λ
  and exact η-repair of w (integer/Fraction; kernel-shape agnostic).
  `round_kernel` must be rewritten: largest-remainder rounding of the full
  length-m vector to denominator 10¹² (no mirroring).
- `search/check_cert.py:check` — exact integer covering/a/b/γ² checker;
  delete/parameterize the single symmetry assert (line 79) and add the
  right-end covering family + `a*b < 8/9` comparison. `hz_to_canonical` is
  baseline-specific (half-kernels), not reusable for asymmetric certs.
- Stage scripts (`stage1..4_search.py`): save/load/upsample/run scaffolding
  pattern reusable; `pack_free` call sites change with parametrization.
- Seed data: Track-B float optima `search/results/stage4_m128_L6_R8.json`
  (and smaller m) as symmetric starting points / symmetrization-test inputs;
  cert JSONs as exact symmetric controls.

**Critical warning for Phase 2 design:** dropping symmetry inside the existing
one-sided system (same covering (1), same a, same b with factor 2) does **not**
give a valid Sidon bound — the right-end covering claim and the factor 2 in b
both come from reflection. A γ < 2√2/3 from that naive model would be an
artifact, not evidence for S014/E016. The valid two-sided model must first be
pinned (Phase 1): e.g. left kernels p^{L,r} with w^{L,r}, right kernels
p^{R,r} (or reflected p^{L,r}) with w^{R,r}, covering on both ends, and
re-derived a (energy, likely averaged over the two kernel families) and b
(1 + (1/m)(left excess + right excess), replacing the factor 2). Only then:
inner QP gains a second covering block; checker gains the second family;
exact target is `a*b < 8/9`.

## 7. Gaps summary

1. Asymmetric/two-sided smoothing lemma: unstated, unproved (S014/E016
   "hypotheses_remaining"). Blocks interpretation of any Phase-2 number.
2. Symmetric floor 2√2/3: empirical + unrefereed forum claim only in these
   materials; SYNTHESIS overstates it as proved.
3. No asymmetric kernel definition, parametrization, or LP code exists;
   reusable core is QP/NNLS + L-BFGS-B with the symmetry seam localized to
   pack/unpack, round_kernel, and one checker assert.
4. Track A Lean (`HouZhaoCert.lean`, `HouZhao.lean`) unbuilt; Lemma 2.1 itself
   unformalized; List↔Finset and F↔h shift bridges open (HOU-ZHAO-SCOPE §3).
5. Prior asymmetric claims (ρ(x)=2x, γ≈0.9428096; "0.9428") unverified, no
   certificates on file, and do not beat the floor even as claimed.
6. Execution-risk flag on clones (HOU-ZHAO-SCOPE §0) — read-only audit only;
   running anything in those trees needs Sven's go-ahead per that note.
