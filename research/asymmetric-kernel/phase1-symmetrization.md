# Phase 1B — Symmetrization test for asymmetric Hou–Zhao kernels (Erdős #30)

**Status labels.** Written analysis only. No LP/QP was run. No Lean check.
All numerical claims below are exact rational arithmetic, verified by hand
from the definitions. The symmetric framework is Hou–Zhao Lemma 2.1 as
recorded locally (`erdos-cook/hou-zhao-attack/research/HOU-ZHAO-SCOPE.md` §2,
`erdos-cook/erdos-30/research/hou-zhao-optimize/README.md`,
`.../search/check_cert.py`). **No local material defines an asymmetric
certificate** — the optimize README only mentions an unrefereed "two-sided
extension" (linear kernel $\rho(x)=2x$, claimed $\gamma\approx0.9428096$,
not verified). So §1 pins the two possible meanings explicitly; the verdict
differs by meaning, and conflating them is the main trap.

## Verdict

**Reflection-averaging fails in general. The exact breaking constraint is
the covering inequality, because it is bilinear in (kernel, boundary
vector).** Everything else behaves well under averaging: the simplices are
convex, $a$ and $b$ each weakly *improve* (exact identities in §2), so
$\gamma^2=ab$ would weakly improve if covering survived and $\bar b>0$.
But the averaged covering value contains two **cross terms** that no
hypothesis controls, and they can drag it below 1. Consequently the
fixed-$\gamma$ feasible set is **not convex** (exact counterexample at
$\gamma=1$, §3), even though it is reflection-invariant in the two-sided
model. Sven's hoped-for implication
"reflection invariance + convexity at fixed $\gamma$ ⟹ asymmetry cannot
beat the floor" therefore does **not** go through as stated: the convexity
premise is false. This does **not** show asymmetry beats
$2\sqrt2/3$; it shows the floor, if it holds asymmetrically, needs a
different proof that prices the cross-term deficit against the $a,b$ gains
(§5).

Two readings of "asymmetric certificate", with opposite morals:

1. **One-sided relaxation** (drop $p_i=p_{m-1-i}$, keep the single covering
   family): reflection is not even feasibility-preserving, and the region
   opened is spurious — $\inf\gamma=0$ (§4). Beating the floor there
   proves nothing about Sidon sets, because the right-boundary covering
   that kernel symmetry was supplying is simply missing.
2. **Two-sided extension** (the meaningful one: independent left/right
   boundary vectors, covering on both sides): reflection invariance holds
   exactly, objective is invariant, but averaging still breaks covering
   via cross terms (§3). This is where a genuine asymmetric proof would
   have to live.

Symmetrization **does** hold in two subcases, proved in §5: common boundary
vector $w^L=w^R$ (average the kernel only), and symmetric kernel
(average the boundary vectors only). The failure needs *both* kernel and
boundary asymmetry simultaneously — precisely the cross terms.

## 1. Definitions pinned

Fix integers $R,m,L\ge1$, $n=Lm$. Mixing weights $\lambda_r\ge0$,
$\sum_r\lambda_r=1$. Kernels $p^{(r)}\in\mathbb R^m$, $p^{(r)}_i\ge0$,
$\sum_i p^{(r)}_i=1$ (symmetry $p_i=p_{m-1-i}$ **not** assumed unless
stated). Boundary vectors $w^{(r)}\in\mathbb R^n$, extended by $w_j=1$ for
$j\ge n$. Covering functional, for $0\le q\le n$:

$$C_q(p,w)=\sum_{i=0}^{m-1} p_i\, w_{q+i},\qquad
a=m\sum_r\lambda_r\sum_i (p^{(r)}_i)^2 .$$

**Symmetric Hou–Zhao (Lemma 2.1, local record).** Each $p^{(r)}$ symmetric,
one $w^{(r)}$ per $r$,
$\sum_r\lambda_r C_q(p^{(r)},w^{(r)})\ge1$ for all $q$,
$b=1+2\big(\tfrac1m\sum_r\lambda_r\sum_{j<n}(w^{(r)}_j)^2-L\big)>0$,
conclusion $F(N)\le N^{1/2}+\sqrt{ab}\,N^{1/4}+O(1)$. In the proof, kernel
symmetry is used exactly once: the right-boundary case of the covering
claim reduces to the left case by reflection
(HOU-ZHAO-SCOPE.md §3, step 2).

**Reflection.** $\tilde p_i=p_{m-1-i}$.

**Asymmetric model A (one-sided relaxation).** Same data and single
covering family $\sum_r\lambda_r C_q(p^{(r)},w^{(r)})\ge1$, same $a,b$,
but $p^{(r)}$ not assumed symmetric. *Not* known to imply the Sidon bound.

**Asymmetric model B (two-sided extension, pinned here).** Data
$(\lambda,p^{(r)},w^{L,(r)},w^{R,(r)})$, covering on both sides

$$\sum_r\lambda_r C_q(p^{(r)},w^{L,(r)})\ge1,\qquad
  \sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})\ge1
  \qquad(0\le q\le n),$$

$$b=1+\frac1m\sum_r\lambda_r\Big[\sum_{j<n}\big((w^{L,(r)}_j)^2-1\big)
+\sum_{j<n}\big((w^{R,(r)}_j)^2-1\big)\Big]>0,$$

$\gamma=\sqrt{ab}$. This is the natural repair of the proof's right-boundary
step: the right side sees the reflected kernel against its own boundary
profile, and $b$ averages the two sides' costs (the factor $2$ in Lemma 2.1
is the special case $w^L=w^R$). **Caveat:** model B is pinned by this
analysis, not quoted from a source; index conventions for the right family
could shift $q$-ranges in a fully derived version. The counterexample in
§3 satisfies every $q\in\{0,1,2\}$ on both sides and fails at $q=0$ after
averaging, so it is robust to such convention shifts. Whether model B
implies the Sidon bound is itself unproved here (it is the "two-sided
extension" the local README flags as unrefereed); §3 is a statement about
its feasible set, not about $F(N)$.

**Reflection in model B** is the involution
$\mathcal R:(\lambda,p,w^L,w^R)\mapsto(\lambda,\tilde p,w^R,w^L)$
(applied per $r$). **Averaging** means the midpoint of a certificate and
its reflection: $\bar p=\tfrac12(p+\tilde p)$ (symmetric),
$\bar w^L=\bar w^R=\tfrac12(w^L+w^R)$.

## 2. Constraint-by-constraint analysis (model B, fixed $\gamma$)

| Constraint | Reflection-invariant? | Convex in joint variables? | Behaviour under reflection-averaging |
|---|---|---|---|
| $\lambda_r\ge0,\ \sum\lambda_r=1$ | Yes ($\lambda$ unchanged) | Yes (simplex) | Unchanged |
| $p^{(r)}_i\ge0,\ \sum_i p^{(r)}_i=1$ | Yes ($\tilde p$ is a permutation) | Yes (simplex) | $\bar p$ symmetric, still a probability vector |
| $w$ unrestricted, tail $w_j=1\ (j\ge n)$ | Yes (sides swap; tail fixed) | Yes (affine) | $\bar w^L=\bar w^R$, tail preserved |
| Covering $\sum_r\lambda_r C_q\ge1$, both sides | **Yes** — the two families swap: left family of $\mathcal R$-image is $\sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})$, the original right family, and vice versa | **No** — bilinear in $(p,w)$ (trilinear with $\lambda$); linear in each argument separately | **Can fail** — cross terms, §3 |
| $b>0$ | Yes ($b$ invariant, below) | No in general ($b$ is convex in $w$, so $\{b>0\}$ is a superlevel set of a convex function) | $\bar b\le b$; positivity must be rechecked, not automatic |
| $ab\le\gamma^2$ (fixed $\gamma$) | Yes ($a,b$ each invariant) | No in general (product of convex functions of different variables) | If $\bar b>0$: $\bar a\bar b\le ab$ — objective is **not** the breaker |

Objective identities (exact, per $r$, then $\lambda$-averaged; using
$\|\tilde p\|=\|p\|$):

$$\sum_i \bar p_i^{\,2}=\sum_i p_i^2-\tfrac14\sum_i\big(p_i-p_{m-1-i}\big)^2,
\qquad\text{so}\qquad
\bar a=a-\frac m4\sum_r\lambda_r\|p^{(r)}-\tilde p^{(r)}\|^2\le a,$$

with equality iff every $p^{(r)}$ with $\lambda_r>0$ is already symmetric.
Similarly

$$\bar b=b-\frac1{4m}\sum_r\lambda_r\|w^{L,(r)}-w^{R,(r)}\|^2\le b,$$

equality iff $w^{L,(r)}=w^{R,(r)}$ wherever $\lambda_r>0$. And
$a(\mathcal R\text{-image})=a$, $b(\mathcal R\text{-image})=b$ exactly
(permutation of summands + swap of sides), so $\gamma$ is
reflection-invariant. The whole question is therefore covering.

**Covering under averaging.** For each $q$, writing
$L_q=\sum_r\lambda_r C_q(p^{(r)},w^{L,(r)})$,
$R_q=\sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})$ (the two quantities
hypothesised $\ge1$) and the cross terms
$X_q=\sum_r\lambda_r C_q(p^{(r)},w^{R,(r)})$,
$Y_q=\sum_r\lambda_r C_q(\tilde p^{(r)},w^{L,(r)})$ (uncontrolled),
bilinearity gives exactly

$$C_q\text{-value of averaged certificate}
=\tfrac14\big(L_q+R_q+X_q+Y_q\big),$$

$$\text{deficit}_q:=1-\tfrac14(L_q+R_q+X_q+Y_q)
=\tfrac14\big[(1-X_q)+(1-Y_q)-\text{slack}^L_q-\text{slack}^R_q\big].$$

Averaging is safe iff cross-term shortfall never exceeds diagonal slack.
Nothing in the hypotheses ensures this. Note the failure is already in the
$(p,w)$ bilinearity: the counterexample has $R=1$, $\lambda_1=1$, so mixing
weights play no role.

## 3. Exact counterexample (model B, $\gamma=1$)

Take $R=1$, $m=2$, $L=1$ (so $n=2$, $q\in\{0,1,2\}$, tail $w_j=1$ for
$j\ge2$), $\lambda_1=1$, and

$$p=(0,1),\qquad w^L=(0,1),\qquad w^R=(1,1).$$

Feasibility, exact:
- Left: $C_0(p,w^L)=0\cdot0+1\cdot1=1$; $C_1(p,w^L)=0\cdot1+1\cdot1=1$;
  $C_2(p,w^L)=1$. ✓
- Right, $\tilde p=(1,0)$: $C_0(\tilde p,w^R)=1$;
  $C_1(\tilde p,w^R)=1\cdot1+0\cdot1=1$; $C_2=1$. ✓
- $a=2(0^2+1^2)=2$.
  $b=1+\tfrac12\big[(0^2+1^2-2)+(1^2+1^2-2)\big]=1-\tfrac12=\tfrac12>0$.
- $\gamma^2=ab=1$, $\gamma=1$.

Its reflection is $\tilde p=(1,0)$, $w^L\!\leftarrow\!(1,1)$,
$w^R\!\leftarrow\!(0,1)$, feasible with the same $a,b,\gamma$ by §2
(direct check identical). The midpoint is

$$\bar p=\big(\tfrac12,\tfrac12\big),\qquad
\bar w^L=\bar w^R=\big(\tfrac12,1\big).$$

- $\bar a=2(\tfrac14+\tfrac14)=1$ (improved from $2$).
- $\bar b=1+\tfrac12\big[2\big(\tfrac14+1-2\big)\big]=\tfrac14$
  (improved from $\tfrac12$), $\bar b>0$ ✓.
- $\bar a\bar b=\tfrac14$, i.e. $\bar\gamma=\tfrac12$ *would* result.
- **Covering at $q=0$:**
  $C_0(\bar p,\bar w)=\tfrac12\cdot\tfrac12+\tfrac12\cdot1=\tfrac34<1$. ✗
  ($q=1$: $\tfrac12\cdot1+\tfrac12\cdot1=1$ ✓; $q=2$: $1$ ✓.)

Cross-term anatomy at $q=0$: $L_0=1$, $R_0=1$, $X_0=C_0(p,w^R)=1$,
$Y_0=C_0(\tilde p,w^L)=w^L_0=0$; average $=(1+1+1+0)/4=3/4$. The single
uncontrolled cross term $Y_0=0$ — reflected kernel against the boundary
profile that was designed to be evaded by the unreflected kernel — is the
entire deficit.

**Consequences.**
(i) The fixed-$\gamma$ feasible set of model B at $\gamma=1$ contains two
points whose midpoint is infeasible: it is **not convex**, for these
parameters, hence no general convexity-at-fixed-$\gamma$ theorem exists.
(ii) Reflection-averaging is not a valid symmetrization map.
(iii) This does **not** exhibit an asymmetric certificate beating the best
symmetric one: here $\gamma=1$ is also achieved symmetrically
($\bar p$ with $w=(1,1)$: $a=1$, $b=1$). Averaging failing and asymmetry
helping are different claims; only the first is proved here. Padding with
duplicate copies embeds the example in any $R\ge1$ (with $\lambda_r>0$ if
desired).

## 4. Model A (one-sided): the region opened is spurious

In model A, reflection $p\mapsto\tilde p$ keeping $w$ is not
feasibility-preserving, and there is no natural $w$-reflection preserving
both the tail condition and covering (reversing the finite vector,
$w_j\mapsto w_{n-1-j}$, preserves $b$ but not covering; see below).
Worse, the feasible region collapses: with $R=1$, $m=2$, $L=1$,
$p=(0,1)$, $w=(0,1+\varepsilon)$, $\varepsilon>0$:

- Covering: $C_0=1+\varepsilon$, $C_1=1$, $C_2=1$ ✓.
- $a=2$, $b=1+2\big(\tfrac{(1+\varepsilon)^2}{2}-1\big)
  =(1+\varepsilon)^2-1=2\varepsilon+\varepsilon^2>0$.
- $\gamma^2=4\varepsilon+2\varepsilon^2\to0$ as $\varepsilon\to0^+$.

So $\inf\gamma=0$ in model A: a kernel concentrated at the far end evades
the only boundary it is tested against, and $b$ can be tuned to $0^+$.
Its reflection $\tilde p=(1,0)$ with the same $w$ has $C_0=w_0=0<1$;
the average $\bar p=(\tfrac12,\tfrac12)$ has
$C_0=(1+\varepsilon)/2<1$ for $\varepsilon<1$; reversing $w$ to
$(1+\varepsilon,0)$ with $\tilde p$ gives $C_1=0<1$. Every naive
reflection/averaging variant breaks covering, and any LP over model A
"beating $2\sqrt2/3$" would be certifying this artefact. **Any asymmetric
search must use model B (or another formulation with both boundaries
priced) for its output to mean anything.** This is the exact constraint
whose absence opens the spurious region: the right-family covering
$\sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})\ge1$.

## 5. What does symmetrize, and what region model B genuinely opens

**Theorem (common-boundary symmetrization).** For all $R,m,L\ge1$, all
$\lambda$ in the simplex, all probability vectors $p^{(r)}$ (not assumed
symmetric), and all $w^{(r)}\in\mathbb R^{Lm}$: if
$\sum_r\lambda_r C_q(p^{(r)},w^{(r)})\ge1$ **and**
$\sum_r\lambda_r C_q(\tilde p^{(r)},w^{(r)})\ge1$ for all $0\le q\le Lm$,
and $b>0$ (Lemma 2.1 formula), then the symmetrized kernels
$\bar p^{(r)}=\tfrac12(p^{(r)}+\tilde p^{(r)})$ with the same
$\lambda,w^{(r)}$ form a symmetric Hou–Zhao certificate with
$\bar b=b$ and $\bar a\le a$, hence $\bar\gamma\le\gamma$.
*Proof.* Covering is linear in $p$ at fixed $w$:
$\sum_r\lambda_r C_q(\bar p^{(r)},w^{(r)})
=\tfrac12\big[\sum_r\lambda_r C_q(p^{(r)},w^{(r)})
+\sum_r\lambda_r C_q(\tilde p^{(r)},w^{(r)})\big]\ge1$.
$\bar p^{(r)}$ is symmetric; $\bar a\le a$ by the §2 identity. ∎
So kernel asymmetry with a *shared* boundary profile buys nothing — the
two-sided covering hypothesis is exactly what averaging needs, and it is
exactly what model A lacks.

**Symmetric-kernel boundary averaging.** If every $p^{(r)}$ is symmetric
but $w^{L,(r)}\ne w^{R,(r)}$ in model B, replacing both by
$\bar w^{(r)}=\tfrac12(w^{L,(r)}+w^{R,(r)})$ preserves covering (linearity
in $w$ at fixed $p$, using $\tilde p=p$ to identify the right family with
$\sum_r\lambda_r C_q(p^{(r)},w^{R,(r)})\ge1$) and weakly decreases $b$
(§2 identity), provided $\bar b>0$. So boundary asymmetry alone also buys
nothing. The genuinely new region of model B is the *joint* asymmetry:
kernel mass shifted toward one end, with the two boundary profiles
specialised to the two orientations — left cost and right cost traded
against each other, $b$ their average, $a$ penalising concentration. In
§3: $p$ sits entirely at the right end, $w^L$ is evaded for free
($w^L_0=0$), $w^R$ pays full price; $b=\tfrac12$ is the average of side
costs $0$ and $1$.

**Reflection-closure (pairing) normal form.** Any model-B certificate can
be doubled to a reflection-closed one at identical $(a,b,\gamma)$: replace
each $r$ by two copies of weight $\lambda_r/2$, the original and its
reflection; each side's covering value becomes
$\tfrac12(L_q+R_q)\ge1$. So asymmetry can be pushed into *pairing* of
kernels, but not eliminated into symmetric kernels by averaging. This is
the correct "WLOG" statement available; it does not reduce model B to
Lemma 2.1.

**Where a floor proof or a floor-breaking certificate must live.** To
convert an asymmetric certificate into a symmetric one at no worse
$\gamma$, one must repair the deficit
$\text{deficit}_q=\tfrac14[(1-X_q)+(1-Y_q)-\text{slack}^L_q-\text{slack}^R_q]$
(e.g. by re-solving the boundary QP for $\bar p$, or an $\eta$-lift of
$\bar w$) at a $b$-cost that the gains
$\Delta a=\frac m4\sum_r\lambda_r\|p^{(r)}-\tilde p^{(r)}\|^2$ and
$\Delta b=\frac1{4m}\sum_r\lambda_r\|w^{L,(r)}-w^{R,(r)}\|^2$ can pay for:
the exact condition is $\bar a\cdot b_{\min}(\bar p)\le ab$ where
$b_{\min}(\bar p)$ is the optimal symmetric boundary cost for $\bar p$.
Averaging alone neither proves this (deficit can be positive, §3) nor
refutes it (§3's example satisfies it with equality via a different $w$).
Whether $\inf\gamma$ over model B at fixed finite $(R,m,L)$ is strictly
below the symmetric infimum, and whether either infimum over all
parameters is $2\sqrt2/3$, are **not** settled by this analysis. Local
evidence is only suggestive: symmetric certificates approach
$2\sqrt2/3\approx0.9428090416$ from above with gap $\sim0.46/m^2$
(certified $0.942837379248193$ at $m=128$), and the unverified asymmetric
linear-kernel claim $0.9428096$ at $m=512$ sits above the floor and
slightly below the symmetric $1/m^2$ extrapolation — consistent with
asymmetry improving finite-$m$ convergence without breaking the floor,
but that claim is unrefereed and unchecked here.

## 6. Implications for the next step (no LP run, per instructions)

- An LP/QP search is only meaningful over model B (both covering families,
  $b$ averaging both sides). Over model A it will trivially "beat the
  floor" (§4) and certify nothing.
- Evidence asymmetry, per Sven's rule: an exact rational model-B
  certificate with $ab<8/9$ (i.e. $\gamma<2\sqrt2/3$) would break the
  floor *for this framework* once model B's implication for $F(N)$ is
  itself proved; an LP failing to beat the floor at some $(R,m,L)$ rules
  out only that grid unless its dual obstruction is proved to extend to
  all parameters. The symmetrization shortcut to a class-wide obstruction
  is now closed off by §3 — a dual argument would have to engage the
  cross terms directly.
- The cheapest decisive finite test, when authorised: fix small
  $(R,m,L)$, compute $\inf\gamma$ over model B vs over symmetric kernels
  with exact rational certification of any gap. A strict gap at finite
  parameters would prove asymmetry genuinely enlarges the reachable region
  (without yet touching the asymptotic floor); no gap at several
  parameters would motivate hunting the repair-cost inequality
  $\bar a\, b_{\min}(\bar p)\le ab$ as a theorem.

## Sources (local)

- `~/workspace/erdos-cook/hou-zhao-attack/research/HOU-ZHAO-SCOPE.md` §2–§3
  (Lemma 2.1 statement; symmetry used in right-boundary covering case).
- `~/workspace/erdos-cook/erdos-30/research/hou-zhao-optimize/README.md`
  (framework, certified symmetric values, unverified asymmetric claim,
  $2\sqrt2/3$ floor status).
- `~/workspace/erdos-cook/erdos-30/research/hou-zhao-optimize/search/check_cert.py`
  (exact symmetric certificate definitions).
- Model B above coincides with the minimal asymmetric extension pinned in
  the parallel Phase 1A note
  (`~/workspace/inverse-path/asymmetric-kernel/phase1-framework-pin.md` §4),
  which arrived while this analysis was being written; the verdicts here
  were derived independently and agree with that pin's formulation.
