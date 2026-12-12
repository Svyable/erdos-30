# Pushing the Sidon constant below 0.9435 — Hou–Zhao optimization (Track B)

Branch: `research/hou-zhao-optimize`. No Lean files touched; no changes to
`research/CHO-SCOPE.md` or the proved `erdos_turan` files.

## The framework (firsthand)

Hou & Zhao, "An Improved Upper Bound for Finite Sidon Sets via
Vector-Valued Smoothing", arXiv:2607.01169v3 (Sep 4, 2026), Theorem 2.1
(Lemma 2.1 in the task brief): any feasible **kernel–boundary system**
— symmetric probability kernels $p^{(r)}$ on $\{0,\dots,m-1\}$,
mixing weights $\lambda_r \ge 0$, $\sum \lambda_r = 1$, boundary vectors
$w^{(r)}$ of length $n = Lm$ — satisfying the finite covering inequalities

$$\sum_r \lambda_r \sum_{i=0}^{m-1} p^{(r)}_i\, w^{(r)}_{q+i} \ge 1
\qquad (0 \le q \le Lm, \; w_j = 1 \text{ for } j \ge Lm)$$

gives $F(N) \le N^{1/2} + \sqrt{ab}\,N^{1/4} + O(1)$ with

$$a = m\sum_r \lambda_r \sum_i (p^{(r)}_i)^2, \qquad
  b = 1 + \frac{2}{m}\sum_r \lambda_r \sum_{j=0}^{Lm-1}
      \big((w^{(r)}_j)^2 - 1\big).$$

Their certificate: $R=8$, $m=32$, $L=4$, $\gamma_0 = \sqrt{ab} =
0.943492590713545 < 0.9435$, 129 covering inequalities.

## Baseline verification (independent, firsthand)

- SHA-256 of the cloned `sidon_certificate_8kernel.py`:
  `957a5afadd849ac4f97c2b71252abb5c796c2db3c91a608ab35097e3c49292a8` —
  matches the hash printed in Lemma 4.1 of arXiv:2607.01169v3.
- I did **not** execute their verifier. I wrote my own exact checker
  (`search/check_cert.py`, integer arithmetic, from the §2 definitions)
  and fed it only the integer tables extracted as data from their file.
  It reproduces $a$, $b$, all 129 covering inequalities, least positive
  slack at $q=127$ ($4735171805469436153/6250000000000000000000000000000$),
  and $\gamma = 0.943492590713545$. Baseline confirmed.

## Search method (my own code, `search/`)

- **Inner problem (exact):** for fixed kernels/weights, minimizing $b$ is
  the strictly convex QP of §3.1; via the dual (§3.3) it is an NNLS
  problem, solved with `scipy.optimize.nnls` on the Cholesky factor of
  $G = \sum_r \lambda_r B_r B_r^T$, plus an active-set polish.
- **Outer problem:** joint optimization of all kernels (free symmetric
  histograms, softmax over half-vectors, mirrored) and mixing weights
  (softmax logits) by L-BFGS-B with an **analytic gradient** derived from
  the envelope theorem on the dual (see `search/gradqp.py`). Gradient
  verified against central finite differences to ~2e-9.
- **Rationalization:** round $\lambda$ to $10^{-8}$, kernels to $10^{-12}$,
  re-solve the boundary QP, round $w$ to $10^{-12}$, then $\eta$-repair
  per Lemma 3.2 (exact rational $\eta$). Final certificates are verified
  exactly with `search/check_cert.py` (no floating point in the checks).

## Results (float search values; certified values below)

| setting | $\gamma$ (float) |
|---|---|
| Hou–Zhao baseline, $m{=}32, L{=}4, R{=}8$ | 0.9434925901 |
| same kernels, $L{=}6$ (L-lift only) | 0.9434925085 |
| joint opt, $m{=}32, L{=}4, R{=}8$ | 0.9432422635 |
| joint opt, $m{=}32, L{=}5, R{=}8$ | 0.9432422188 |
| joint opt, $m{=}32, L{=}4, R{=}10$ / $R{=}12$ | 0.9432422566 / 0.9432422559 |
| joint opt, $m{=}48, L{=}6, R{=}8$ | 0.9430054397 |
| joint opt, $m{=}48, L{=}6, R{=}11$ | 0.9430054397 |
| joint opt, $m{=}64, L{=}6, R{=}8$ | 0.9429206364 |
| joint opt, $m{=}64, L{=}8, R{=}8$ | 0.9429206364 |
| joint opt, $m{=}96, L{=}6, R{=}8$ | 0.9428591471 |
| joint opt, $m{=}128, L{=}6, R{=}8$ | 0.9428373792 |

Findings:
- Joint optimization beats the greedy continuation by $2.5\times10^{-4}$
  already at the paper's own grid ($m{=}32$).
- More kernels past $R{=}8$ add nothing (≤ $10^{-8}$) at $m{=}32$ and
  $m{=}48$; $L > 6$ adds nothing (≤ $10^{-10}$).
- The gain is in grid resolution: $\gamma(m) - 2\sqrt2/3 \propto 1/m^2$
  empirically (gaps $4.33\times10^{-4}$, $1.96\times10^{-4}$,
  $1.12\times10^{-4}$ at $m = 32, 48, 64$), consistent with the
  $2\sqrt2/3 = 0.9428090\ldots$ floor claimed (unrefereed) for this
  framework on the Erdős #30 forum.

## Certified results (exact rational arithmetic)

| certificate | $\gamma$ (exact) | bound beaten |
|---|---|---|
| `certs/cert_m32_L5_R8.json` | 0.943242218836021 | < 0.94325 |
| `certs/cert_m48_L6_R8.json` | 0.943005439704227 | < 0.94301 |
| `certs/cert_m64_L6_R8.json` | 0.942920636453995 | < 0.94293 |
| `certs/cert_m96_L6_R8.json` | 0.942859147075093 | < 0.94287 |
| `certs/cert_m128_L6_R8.json` | 0.942837379248193 | < 0.94284 |

Further grids ($m{=}192$, …) would gain only ~$10^{-5}$ each by the
$1/m^2$ trend, at ~$8\times$ the compute per step; $m{=}128$ is the
stopping point for this track.

Verify any certificate with (Python 3.9+, stdlib only, from the repo root):

```
python3 research/hou-zhao-optimize/search/check_cert.py research/hou-zhao-optimize/certs/<cert>.json
```

It checks normalizations, symmetry, nonnegativity, every covering
inequality, the exact values of $a$ and $b$, $b > 0$, and
$\gamma^2 < \text{bound}^2$. The search code lives in
`research/hou-zhao-optimize/search/` (optimizer + rationalizer + stage
logs/results); the Hou–Zhao baseline tables used for the independent
baseline check are in `search/hz_baseline_data.json` (integer data
extracted from their certificate file, SHA-256-pinned — see
`search/extract_hz_data.py`). The Hou–Zhao repository itself is not
vendored here; it is at https://github.com/HbZhao1/sidon-vector-smoothing.

## Forum claims — firsthand status

- **0.94325 (Josh Madeiros, erdosproblems.com #30, Aug 17, 2026):**
  $\gamma = 0.943244449828$ at $L{=}5$, inside the Hou–Zhao framework;
  certificate package by email only, arXiv note "prepared for submission".
  **Not independently verified** (no public certificate found), but my own
  joint optimization reproduces — and slightly beats — both his numbers
  (0.9432422188 at $L{=}5$; 0.9432422635 at $m{=}32, L{=}4$ vs his
  fallback 0.943260253), which corroborates the method, not his certificate.
- **0.9428096 (anonymous forum update, johnakwei/Science PDFs):**
  linear kernel $\rho(x)=2x$, $m{=}512$, $L{=}8$, **asymmetric kernels** —
  rests on an unrefereed "two-sided extension" of Theorem 2.1, not on
  Lemma 2.1 as stated, with certificates "available on request".
  **Not verified, and out of scope for this track** (symmetric framework
  only). Its claimed floor $2\sqrt2/3$ is used here only as an
  extrapolation guide, not as a result.
- **Tao et al. 0.97633:** informal/unpublished, superseded by Hou–Zhao;
  not used.

## What this does and does not do

- It improves the *constant* in $F(N) \le N^{1/2} + \gamma N^{1/4} + O(1)$
  inside the Hou–Zhao framework, with exact certificates. It does not
  prove Lemma 2.1 (that is Track A / the formalization lane), does not
  touch the exponent $1/4$, and does not claim anything about the
  asymmetric extension.
- Every number above the "Certified results" table is a floating-point
  search value, not a theorem. The certified rows are the results.
