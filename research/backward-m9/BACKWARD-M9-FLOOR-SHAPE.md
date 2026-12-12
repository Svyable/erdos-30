# Backward M9 — the forced shape at the framework floor (Sidon / Erdős 30)

**Status: computational evidence + written proof. NOT a Lean theorem.
No Lean files are touched; no lake build was run (none is needed).**

## Verdict (first)

**OPEN, with the exact obstruction named. The floor $2\sqrt2/3$ is NOT
attainable by any finite kernel in the symmetric framework — it is a limit
object only.** The forced shape at saturation is identified exactly (a
continuum mixture of centred boxcars with an optimal width law, covering
tight everywhere, dual density solving a Wiener–Hopf equation), and every
finite-$m$ realization of it leaves a strictly positive gap
$\gamma(m)-2\sqrt2/3 = c/m^2$ with $c \approx 0.47 > 0$, the same constant
across three independent families. No single kernel comes close: the scalar
($R=1$) framework has its own strictly higher floor
$\gamma_1^* = 0.9461473014$, constant in $m$.

**Named next attack.** Beating $2\sqrt2/3$ requires leaving the smoothing
framework entirely: the three-defect / inverse route, specifically the
**middle-fill problem** — can one Sidon middle fill the remaining
short-distance holes at several scales at once (BULK-CLUSTER-BUDGET's open
question)? The endpoint-only bridge is dead (endpoint realizability) and the
HZ quantitative inverse penalty ($\eta \ge 8.5\times10^{-13}$) is seven
orders of magnitude too small. Secondarily: certify the barrier itself, i.e.
prove $\inf\sqrt{ab} = 2\sqrt2/3$ over the continuum problem (Wiener–Hopf
analysis of the KKT system below); and, ranked below both, the two-sided /
asymmetric extension of Lemma 2.1, which per Akw26 would only confirm the
same barrier, not beat it.

## 1. Setup and the gap-cancellation identity

Framework: Hou–Zhao Lemma 2.1 (arXiv:2607.01169v3 §2). Symmetric probability
kernels $p^{(r)}$ on $\{0,\dots,m-1\}$, mixing weights $\lambda_r \ge 0$,
$\sum\lambda_r = 1$, boundary vectors $w^{(r)}$ on $\{0,\dots,Lm-1\}$
($w_j = 1$ for $j \ge Lm$), covering
$\sum_r\lambda_r\sum_i p^{(r)}_i w^{(r)}_{q+i} \ge 1$ ($0 \le q \le Lm$),
$a = m\sum_r\lambda_r\sum_i (p^{(r)}_i)^2$,
$b = 1 + \frac{2}{m}\sum_r\lambda_r\sum_j ((w^{(r)}_j)^2 - 1)$,
$\gamma = \sqrt{ab}$, and $F(N) \le N^{1/2} + \gamma N^{1/4} + O(1)$.

With $\rho = \sqrt{2b/a}$ the gap-cancellation identity (brief / PR #38) is

$$E + 2C = b - \frac{2\rho}{3}, \qquad
  \sqrt{\frac{a}{b}}\,(E+2C) = \sqrt{ab} - \frac{2\sqrt2}{3},$$

where $E \ge 0$ is the variance penalty and $C \ge 0$ the covering penalty
of the transferred profile. The second equality is pure algebra:
$\sqrt{a/b}\cdot(2\rho/3) = \frac23\sqrt{a/b}\sqrt{2b/a} = 2\sqrt2/3$.
Saturation $\gamma = 2\sqrt2/3$ therefore forces $E = C = 0$.

**Exact verification at the $m=128$ certificate** (exact `Fraction`
replay, `trend.py`):

| quantity | value |
|---|---|
| $a$ | $1.3225455746939083$ |
| $b$ | $0.6721449458657329$ |
| $\gamma = \sqrt{ab}$ | $0.9428373792481933$ |
| $\rho = \sqrt{2b/a}$ | $1.0081871160876237$ |
| $b - 2\rho/3$ | $2.0201807317099529\times10^{-5}$ |
| $\sqrt{a/b}\,(b-2\rho/3)$ | $2.8337666130031292\times10^{-5}$ |
| $\gamma - 2\sqrt2/3$ | $2.8337666129862882\times10^{-5}$ |

The two sides of the identity agree to $1.7\times10^{-16}$ (float rounding).
The brief's quoted split reproduces it: scaled variance penalty
$2.1709365\times10^{-5}$ and scaled covering penalty $6.628301\times10^{-6}$
give $E = 1.5476518\times10^{-5}$, $2C = 4.7252889\times10^{-6}$,
$E+2C = 2.0201807\times10^{-5}$ (relative difference $4.6\times10^{-9}$,
consistent with the 7-digit quoted values).

## 2. The forced shape (derivation)

Continuum limit $m\to\infty$: $p^{(r)}_i \approx \frac1m\varphi_r(i/m)$,
$w^{(r)}_j \approx \psi_r(j/m)$, $\varphi_r$ a symmetric density on $[0,1]$,
$\psi_r$ on $[0,L]$ ($=1$ beyond), covering
$\sum_r\lambda_r(\varphi_r*\psi_r)(q) \ge 1$, $a\to\sum_r\lambda_r\int\varphi_r^2$,
$b\to 1+2\sum_r\lambda_r\int_0^L(\psi_r^2-1)$.

**What saturation forces.**

1. **$(a,b)\to(4/3,\,2/3)$, $\rho\to1$.** Certified trend (exact replay):

   | $m$ | $a$ | $b$ | $\gamma-2\sqrt2/3$ |
   |---|---|---|---|
   | 32 (HZ) | $1.273162$ | $0.699187$ | $6.84\times10^{-4}$ |
   | 32 | $1.294118$ | $0.687500$ | $4.33\times10^{-4}$ |
   | 48 | $1.306665$ | $0.680556$ | $1.96\times10^{-4}$ |
   | 64 | $1.313132$ | $0.677083$ | $1.12\times10^{-4}$ |
   | 96 | $1.319705$ | $0.673623$ | $5.01\times10^{-5}$ |
   | 128 | $1.322546$ | $0.672145$ | $2.83\times10^{-5}$ |

   $a(m)-4/3 \approx -1.3/m$, $b(m)-2/3 \approx +0.67/m$: the $1/m$
   deviations are tangent to the hyperbola $ab=8/9$ (they cancel in the
   product — this is the gap cancellation at work), leaving a $1/m^2$ gap.
   The Var26 family sits exactly on the barrier curve $a+b=2$ with
   $\gamma^2 = a(2-a)$ ($a=349525/262144$ at $m=1024$).
2. **Covering tight everywhere.** At the $m=128$ certificate all 769
   covering slacks are $\sim10^{-12}$ (relative), except $q=1,3$
   ($\sim10^{-4}$); only $q=Lm$ is exactly $0$ (forced). The float optimum
   has $\text{slack}_{\min}\approx-3\times10^{-15}$ and primal–dual gap
   $1.6\times10^{-12}$. In the limit the constraint is tight on all of
   $[0,L]$.
3. **KKT shape.** For fixed kernels the boundary problem is the strictly
   convex QP of §3.1. With the constraint tight everywhere, stationarity
   gives one common dual density $\mu \ge 0$ on $[0,L]$ with
   $$2\psi_r = \mu \star \varphi_r \qquad\text{for every } r,$$
   and tightness gives the Wiener–Hopf-type equation
   $$\tfrac12\sum_r\lambda_r\,(C_r * \mu) = 1, \qquad
     C_r = \varphi_r * \tilde\varphi_r\ \text{(autocorrelation)}.$$
   So the forced boundary shape is a $\varphi_r$-smoothing of a single
   dual density, and the forced kernel shape is whatever mixture makes
   (1)–(3) hold with $(a,b)=(4/3,2/3)$.
4. **The mixture is a continuum of centred boxcars.** The decisive
   computation (§3A below): the centred-boxcar family (widths $2,\dots,m$)
   with its *optimized* mixing law reproduces the free $R=8$ optimum at
   $m=128$ to $2\times10^{-8}$ in $\gamma$. The forced shape is therefore
   the boxcar family with its optimal width law — a continuum of widths in
   the limit — not any single closed-form kernel. The mixture-average
   kernel is *not* pinned by saturation: the boxcar optimum has
   $\bar\varphi(0,\tfrac18,\tfrac14,\tfrac38,\tfrac12) =
   (0.06,\,0.795,\,1.169,\,1.305,\,1.323)$ while the free $R=8$ optimum has
   $(0.198,\,0.882,\,0.96,\,1.20,\,1.979)$, yet both give the same $\gamma$
   to $2\times10^{-8}$. The operative object is the (kernel, weight) pairs
   plus the dual $\mu$, not the average kernel.

## 3. Attainability tests (does any kernel realize the shape?)

All runs use the in-repo inner QP (paper §3.1) — a new Toeplitz fast
solver (`fast_inner.py`), verified against `fastqp.solve_boundary_fast`
and `gradqp.solve_with_grad` to 12 digits in $\gamma$ and $10^{-14}$ in
gradients (see §5).

### A. Centred boxcars with optimized mixing law — REACHES the free optimum

Widths $k=2,4,\dots,128$ ($R=64$), $\lambda$ optimized by L-BFGS-B with the
analytic $\lambda$-gradient (envelope theorem):

$$\gamma = 0.9428373988,\quad a = 1.323269,\quad b = 0.671777,\quad
  \text{gap} = 2.8357\times10^{-5},\quad \text{gap}\cdot m^2 = 0.4646,$$

vs the free $R=8$ optimum $\gamma = 0.9428373792$ (gap$\cdot m^2 = 0.4643$).
Agreement to $2\times10^{-8}$. The optimal law is steeply weighted to wide
boxcars: $\lambda(2,8,16,32,64,96,128) =
(0.00000,\,0.00002,\,0.00012,\,0.00096,\,0.00750,\,0.02560,\,0.05986)$.
Power-law mixing laws do NOT work: $\lambda\sim k^0,k^1,k^2$ give
$\gamma = 1.1805,\,0.9724,\,0.9455$ at $m=128$ — the last stalls at gap
$2.66\times10^{-3}$ with no $1/m^2$ decay. The width law must be optimized;
it is the shape.

### B. Single kernels — ALL stall above the floor

| family ($R=1$) | $\gamma$ at $m=128$ | gap | $m$-dependence |
|---|---|---|---|
| tent $4\min(x,1-x)$ | $0.9854231536$ | $4.26\times10^{-2}$ | none (gap$\cdot m^2\propto m^2$) |
| uniform | $1.0000000000$ | $5.72\times10^{-2}$ | none |
| $1-\cos(2\pi x)$ | $0.9891537841$ | $4.63\times10^{-2}$ | none |
| parabola $6x(1-x)$ | $0.9912432174$ | $4.84\times10^{-2}$ | none |
| Gaussian ($\sigma=0.25$) | $0.9876183998$ | $4.48\times10^{-2}$ | none |

Free $R=1$ optimization (L-BFGS-B, analytic gradient; reproduces paper
Table 1 at $m=32$):

$$\gamma_1^* = 0.9461473014,\quad a = 1.773307,\quad b = 0.504817,$$

**identical to 10 digits at $m=32, 64, 128$** (L-BFGS-B converges in 2–3
iterations from the upsampled start; the optimum is a fixed point of dyadic
refinement). Optimal $R=1$ kernel:
$\varphi(0,\tfrac18,\tfrac14,\tfrac38,\tfrac12) =
(0.093,\,0.401,\,0.806,\,1.468,\,3.609)$.
The scalar framework has its own strictly higher floor
$0.9461473014$ — a single kernel can never realize the forced shape. The
mixture is essential, not an accelerator.

### C. The gap law — the floor is a limit, never attained at finite $m$

$$\gamma(m) - \frac{2\sqrt2}{3} = \frac{c}{m^2},\qquad c \approx 0.45\text{–}0.47 > 0,$$

| family | $m$ | gap | gap$\cdot m^2$ |
|---|---|---|---|
| Track B $R=8$ (exact certs) | 32 | $4.33\times10^{-4}$ | $0.444$ |
| Track B $R=8$ (exact certs) | 48 | $1.96\times10^{-4}$ | $0.452$ |
| Track B $R=8$ (exact certs) | 64 | $1.12\times10^{-4}$ | $0.457$ |
| Track B $R=8$ (exact certs) | 96 | $5.01\times10^{-5}$ | $0.462$ |
| Track B $R=8$ (exact certs) | 128 | $2.83\times10^{-5}$ | $0.464$ |
| Boxcar, optimal $\lambda$ | 128 | $2.84\times10^{-5}$ | $0.465$ |
| Boxcar, optimal $\lambda$ | 256 | $7.22\times10^{-6}$ | $0.473$ |
| Var26, centred uniform (quoted) | 1024 | $4.50\times10^{-7}$ | $0.471$ |
| Nutz26 (quoted) | 8192 | $<7.03\times10^{-9}$ | $<0.472$ |

Least-squares fit on the five exact Track B points: $c = 0.4459$ (ratios
$0.995$–$1.041$). The boxcar and literature points cluster at
$c \approx 0.47$; the $m=256$ boxcar point was computed here
($\gamma = 0.9428162595$, $a = 1.333151$, $b = 0.666768$ — note $(a,b)$
now within $2\times10^{-4}$ of $(4/3,2/3)$). A free $R=8$ optimization at
$m=256$ warm-started from the upsampled $m=128$ certificate was started
but not completed on this VM (each inner solve $\sim$30–60s at $n=1536$;
killed after $\sim$9 min with no eval output); the upsampled point itself
gives $\gamma = 0.9428373792$ (upsampling preserves $\gamma$ exactly), and
the boxcar $m=256$ point above serves as the $m=256$ extension instead.

At every finite $m$ the gap is strictly positive and decays only as
$1/m^2$: $E+2C = b-2\rho/3 > 0$ at every finite $m$ (table in §1:
$2.02\times10^{-5}$ at $m=128$), and it can only vanish in the
$m\to\infty$ limit. **No finite kernel realizes $E=C=0$.** The obstruction
is discretization: the continuum optimizer is a continuum of boxcar widths
with a smooth width law plus a tight-everywhere dual density $\mu$; finite
$m$ samples both at resolution $1/m$, and the sampling error is exactly
the $c/m^2$ gap.

## 4. Named next attack

1. **Leave the smoothing framework (to beat $2\sqrt2/3$).** The floor is
   a barrier for the whole smoothing method (Akw26's claim, unrefereed:
   $\gamma \ge 2\sqrt2/3$ for every HZ certificate, symmetric or
   two-sided). The live route inside this program is the three-defect /
   inverse route — the **middle-fill problem**: can one Sidon middle fill
   the remaining short-distance holes at several scales at once? (Endpoint
   profiles can coexist — ENDPOINT-REALIZABILITY — so the endpoint bridge
   is dead; the quantitative inverse penalty $\eta \ge 8.5\times10^{-13}$
   is seven orders of magnitude too small.)
2. **Certify the barrier.** Prove $\inf\sqrt{ab} = 2\sqrt2/3$ over the
   continuum problem, via the Wiener–Hopf analysis of the KKT system in
   §2. This turns the numerical $c/m^2$ law into a theorem and closes the
   "is the floor really the infimum?" question that this note answers only
   computationally.
3. **Two-sided / asymmetric extension of Lemma 2.1** (forum linear kernel
   $\rho(x)=2x$, claimed $0.9428096$). Ranked below (1)–(2): per Akw26 it
   would only confirm the same barrier, not beat it — and the extension
   itself is unproved.

## 5. Methods and reproducibility

Scripts in `research/backward-m9/` (run from that directory; they import
the in-repo `research/hou-zhao-optimize/search/` code):

- `trend.py` — exact `Fraction` replay of all certificates + gap law +
  identity check. Stdlib only.
- `fixed_kernel.py` — $R=1$ fixed-shape scan at $m=64,128,256$.
- `m9_opt3.py` — (A) boxcar $\lambda$-optimization at $m=128$, (B) free
  $R=1$ at $m=32,64,128$, (C) free $R=8$ at $m=256$ (started, not
  completed on this VM — see §3C). Uses `fast_inner.py`.
- `m9_m256.py` — boxcar $\lambda$-optimization at $m=256$ (the $m=256$
  gap-law point). Result in `boxcar_lambda_m256.json`.
- `fast_inner.py` — Toeplitz fast inner QP: $G=\sum_r\lambda_rB_rB_r^T$
  is Toeplitz from the kernel autocorrelations plus a truncated-corner
  correction (one cross-correlation per corner row/kernel), then Cholesky
  + NNLS + envelope-theorem gradients. Verified in its `__main__` block
  against `fastqp.solve_boundary_fast` and `gradqp.solve_with_grad`:
  $\gamma$ agrees to 12 digits, $\lambda$-gradients to $\sim10^{-14}$,
  packed gradients to $\sim10^{-16}$.

Float optima are not certificates: only the exact rational certificates
in `research/hou-zhao-optimize/certs/` are. The boxcar and $R=1$ optima
above are float values from the QP + L-BFGS-B search, reported as such.

## 6. Honest labeling

- **Written proof:** the gap-cancellation identity (§1, verified exactly
  at $m=128$), the KKT / Wiener–Hopf derivation of the forced shape (§2,
  items 2–3), the $1/m$ tangency structure of $(a(m),b(m))$.
- **Computational evidence:** the gap law $c/m^2$ with $c\approx0.47$
  (7 points, $m=32$–$8192$), the boxcar-family match to the free optimum
  ($2\times10^{-8}$), the $R=1$ stall at $0.9461473014$ (3 grid sizes),
  the fixed-shape stalls. The claim "no finite $m$ attains the floor"
  rests on the $c/m^2$ law with $c>0$ holding across families — it is
  evidence, not a theorem; the theorem to prove is item 2 of §4.
- **Not claimed:** no Lean theorem, no new Sidon bound, no certificate
  below $0.9428373792$. The free $R=8$ optimum at $m=256$ was not run to
  completion on this VM (see §3C); the $m=256$ gap-law point is the boxcar
  optimum instead.
- **Sources:** Hou–Zhao arXiv:2607.01169v3 §§2–3; Track B certificates
  (PR #4, commit `7a6e76d`); Tao's optimization catalog constants/5a
  (Var26 / Nutz26 / Akw26 rows, quoted as unrefereed); unsolved-math-lab
  PR #38 (gap-cancellation split, quoted values).
