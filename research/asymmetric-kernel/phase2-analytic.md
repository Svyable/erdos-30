# Phase 2B — Analytic gap / dual obstruction for asymmetric Hou–Zhao model B (Erdős #30)

**Status:** written analysis only. No LP/QP search, no Lean check, no new Sidon
bound claimed. Exact rational examples are checked by hand. Model B is the
two-sided extension pinned in Phase 1A §4 / Phase 1B §1: kernels
$p^{(r)}$ probability vectors (not assumed symmetric), $\tilde p_i=p_{m-1-i}$,
weights $\lambda_r\ge0$, $\sum\lambda_r=1$, boundary vectors
$w^{L,(r)},w^{R,(r)}\in\mathbb R^n$, $n=Lm$, tail value $1$, covering
$\sum_r\lambda_r C_q(p^{(r)},w^{L,(r)})\ge1$ and
$\sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})\ge1$ for $0\le q\le n$, where
$C_q(p,w)=\sum_{i=0}^{m-1}p_iw_{q+i}$ with $w_j=1$ for $j\ge n$;
$a=m\sum_r\lambda_r\|p^{(r)}\|^2$,
$b=1+\frac1m\sum_r\lambda_r\big[\|w^{L,(r)}\|^2-n+\|w^{R,(r)}\|^2-n\big]$,
$\gamma=\sqrt{ab}$, $b>0$.

## Verdict

1. **At fixed $a$-budget, asymmetry can strictly beat the symmetric
   $\Phi$-optimum.** Exact example in §2:
   $\Phi(P)+\Phi(\tilde P)=3<4=2\Phi_{\mathrm{sym,opt}}(a'\le2)$.
   But its product $ab$ only ties the symmetric optimum. Fixed-$a$
   $\Phi$-comparison is therefore the wrong no-gain statement: the symmetric
   competitor may use strictly smaller actual $a$, and $\gamma$ prices the
   product, not the budget.
2. **No proof is found here that $\inf ab$ over model B equals the symmetric
   infimum at finite $(m,L,R)$, nor that $ab\ge 8/9$ over model B.** The
   symmetrization obstruction is priced exactly in §4: the covering deficit
   of the averaged certificate is the bilinear cross term
   $C_q(\delta,\omega)$ in kernel asymmetry $\delta$ and boundary asymmetry
   $\omega$. A sharp repair-cost inequality for that deficit is the exact
   missing lemma (ML-REPAIR, §4.3). A single dual test vector $y$ gives an
   exact obstruction template (§5) but the simple explicit choice only proves
   $ab\gtrsim 1/2$; whether one $y$ (depending on $m,L,a$ but not on the
   ensemble) can prove $ab\ge8/9$ is itself open here (ML-DUAL, §5.3) and may
   fail by a minimax gap.
3. **Three statements must not be conflated** (§6): finite-parameter no-gain
   vs symmetric, model-B floor $ab\ge8/9$, symmetric floor $ab\ge8/9$.
   The second implies the third; the first plus the third implies the
   second; neither the first nor the third is proved in the Phase 1
   materials, and finite gain above the floor is compatible with the floor.
4. **Model B $\Rightarrow$ Sidon bound is proof-shaped but unproved** (§7).
   The gaps are index/partition/rounding details in the right-end covering
   case, not an identified conceptual failure; until they are pinned and
   checked, a model-B certificate below $2\sqrt2/3$ would break the
   *framework* floor, not yet Erdős #30's constant.

## 1. Normalization check: $b^*=1+(\Phi(P)+\Phi(\tilde P))/m-2L$ ✓

For an ensemble $P=(\lambda,p^{(r)})_r$ let
$$\Phi(P)=\min_w \sum_r\lambda_r\|w^{(r)}\|^2
\quad\text{s.t.}\quad \sum_r\lambda_r C_q(p^{(r)},w^{(r)})\ge1\ \ (0\le q\le n),$$
the Phase 1A §3.1 QP value (feasible: $w\equiv1$; $q=n$ is equality).
For fixed $(\lambda,p)$ the two sides of model B decouple, so optimal
$w^L,w^R$ give $\Phi(P),\Phi(\tilde P)$ respectively, and since $n=Lm$,
$$b^*=1+\frac1m\big[\Phi(P)-Lm+\Phi(\tilde P)-Lm\big]
=1+\frac{\Phi(P)+\Phi(\tilde P)}m-2L.\qquad\checkmark$$
Symmetric case $p=\tilde p$, $w^L=w^R$: $b^*=1+2\Phi(P)/m-2L
=1+2(\Phi(P)/m-L)$, matching Lemma 2.1. Continuum scaling is consistent:
$p_i\approx\rho(i/m)/m$ gives $a\to\sum_r\lambda_r\int\rho_r^2$ and
$\Phi/m\to L+\sum_r\lambda_r\int_0^L(W_r^2-1)$.

**Correction to Phase 1B §2.** With $\bar w=(w^L+w^R)/2$ used on both sides,
$$b-\bar b=\frac1{2m}\sum_r\lambda_r\|w^{L,(r)}-w^{R,(r)}\|^2,$$
not $\frac1{4m}\sum_r\lambda_r\|\cdot\|^2$ as stated there. Check on the
Phase 1B §3 example: $b=\tfrac12$, $\bar b=\tfrac14$, difference $\tfrac14
=\frac1{2\cdot2}\cdot1$. The $\bar a$ identity
$\bar a=a-\frac m4\sum_r\lambda_r\|p^{(r)}-\tilde p^{(r)}\|^2$ is correct.
Below, $\Delta a:=a-\bar a=m\sum_r\lambda_r\|\delta^{(r)}\|^2$ and
$\Delta b:=b-\bar b=\frac2m\sum_r\lambda_r\|\omega^{(r)}\|^2$, where
$\delta=(p-\tilde p)/2$, $\omega=(w^L-w^R)/2$ (per $r$).

## 2. Fixed-$a$ $\Phi$ gain is real; product gain is the question

**Example (exact).** $R=1$, $m=2$, $L=1$, $p=(0,1)$, $\tilde p=(1,0)$,
$a=2$. $\Phi(p)=1$ ($w=(0,1)$; constraint $q=0$ forces $w_1\ge1$).
$\Phi(\tilde p)=2$ ($q=0,1$ force $w_0,w_1\ge1$). Sum $=3$,
$b^*=1+\tfrac32-2=\tfrac12$, $ab=1$.
The only symmetric kernel at $m=2$ is $(\tfrac12,\tfrac12)$, $a=1$,
$\Phi=2$ ($w=(1,1)$ forced), $b=1$, $ab=1$. Hence
$$\Phi(P)+\Phi(\tilde P)=3<4=2\Phi_{\mathrm{sym,opt}}(a'\le a),$$
a strict fixed-budget $\Phi$ gain, with **equal** product. More generally
$p=\delta_k$ (any $m,L$): $\Phi(\delta_k)=n-k$,
$\Phi(\delta_{m-1-k})=n-m+1+k$, sum $=2n-m+1$, $b^*=1/m$, $a=m$, $ab=1$
exactly. Concentration trades $a$ against $b$ at product $1$ along this
family; beating $8/9$ needs the ensemble mechanism, not skewness alone.

Consequences: (i) any claimed inequality
$\Phi(P)+\Phi(\tilde P)\ge2\Phi_{\mathrm{sym,opt}}(a'\le a)$ is **false**;
(ii) $\Phi$ is not convex along reflection segments:
$\Phi(p)+\Phi(\tilde p)=3<4=2\Phi(\bar p)$ here, consistent with the dual
representation $\Phi(P)=\max_{y\ge0}f_y(P)$ where each
$f_y(P)=c(P)^\top y-\tfrac14y^\top G(P)y$ is *concave* in $P$ at fixed
$\lambda$ ($G=BD^{-1}B^\top$, $B$ linear in $p$), so convexity of $\Phi$
was never available; (iii) the correct comparisons are the Pareto frontier
$b$ vs actual $a$, i.e. $\inf ab$, at fixed $(m,L,R)$ and in the scaling
limit $m\to\infty$ with $a,b=O(1)$.

## 3. Ensemble doubling: reflection-closed normal form (exact)

Let $P^{\mathrm{dbl}}$ be the ensemble with copies
$(\lambda_r/2,p^{(r)})$ and $(\lambda_r/2,\tilde p^{(r)})$. Then
$a(P^{\mathrm{dbl}})=a(P)$, $\widetilde{P^{\mathrm{dbl}}}=P^{\mathrm{dbl}}$
as a multiset, and
$$\Phi(P^{\mathrm{dbl}})\le\tfrac12\big(\Phi(P)+\Phi(\tilde P)\big),$$
by assigning the optimal $w^L$ to the $p^{(r)}$ copies and $w^R$ to the
$\tilde p^{(r)}$ copies: each side's covering value is the average of two
values $\ge1$, and the cost is the average of the two $\Phi$'s. Hence, with
$R$ unrestricted (doubling allowed), model-B infimum at fixed $a$ is
approached by reflection-closed ensembles, for which
$b^*=1+2\Phi(P^{\mathrm{dbl}})/m-2L$. This pushes asymmetry into *pairing*
of mirror kernels with specialised boundary profiles; it does not produce
symmetric kernels. If $R$ is capped, the normal form costs $R\to2R$ and
comparisons must say so.

## 4. Cross-term pricing and the repair problem

### 4.1 Exact deficit identity

Write $p=\bar p+\delta$, $\tilde p=\bar p-\delta$,
$w^L=\bar w+\omega$, $w^R=\bar w-\omega$ per $r$ ($\omega$ tail $0$).
With $L_q,R_q,X_q,Y_q$ as in Phase 1B §2 (diagonal and cross covering
values, $\lambda$-averaged), bilinearity gives
$$\tfrac14(L_q+R_q+X_q+Y_q)=\sum_r\lambda_r C_q(\bar p^{(r)},\bar w^{(r)}),
\qquad
\sum_r\lambda_r C_q(\bar p^{(r)},\bar w^{(r)})
=\tfrac12(L_q+R_q)-\sum_r\lambda_r C_q(\delta^{(r)},\omega^{(r)}).$$
Since $L_q,R_q\ge1$, the averaged certificate's deficit satisfies
$$\mathrm{deficit}_q:=\Big[1-\sum_r\lambda_rC_q(\bar p^{(r)},\bar w^{(r)})\Big]_+
\le\Big[\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})\Big]_+
\le\sqrt{\Delta a\,\Delta b/2},$$
the last step by Cauchy–Schwarz
($|\sum_r\lambda_rC_q(\delta,\omega)|
\le(\sum_r\lambda_r\|\delta^{(r)}\|^2)^{1/2}
(\sum_r\lambda_r\|\omega^{(r)}_{\text{block }q}\|^2)^{1/2}$).
So the deficit is *second order* in asymmetry — product of the two
asymmetry measures whose squares are the gains $\Delta a,\Delta b$ — even
though it can be positive (Phase 1B §3: deficit $1/4$ at $q=0$,
$\Delta a=1$, $\Delta b=1/4$, bound $\sqrt{1/8}\approx0.354$ ✓).

### 4.2 Two repairs, neither sharp

**Max repair.** $w^{\max}_j=\max(w^L_j,w^R_j)$ is feasible for $\bar P$:
$\sum_r\lambda_rC_q(\bar p^{(r)},w^{\max,(r)})
\ge\max\{\tfrac12(L_q+Y_q),\tfrac12(X_q+R_q)\}\ge1$ since
$(L_q+Y_q)+(X_q+R_q)\ge2$. Its cost is
$b_{\min}(\bar P)\le b+\frac1m\sum_r\lambda_r\sum_j
\big|(w^{L,(r)}_j)^2-(w^{R,(r)}_j)^2\big|$.
The excess is *first order* in $\|\omega\|$, while $\Delta a,\Delta b$ are
second order, so this repair cannot prove no-gain for small asymmetry
(it is tight in the §2 example, where asymmetry is maximal).

**Quadratic-lift repair.** Let
$\tau^2=\sum_r\lambda_r\sum_i(\delta^{(r)}_i)^2/\bar p^{(r)}_i$
($0/0:=0$; note $|\delta_i|\le\bar p_i$ since $p,\tilde p\ge0$).
By Cauchy–Schwarz with weights $\bar p$,
$\mathrm{deficit}_q\le\tau\sqrt{Z_q}$ where
$Z_q=\sum_r\lambda_r\sum_i\bar p^{(r)}_i(\omega^{(r)}_{q+i})^2$.
Hence for any $\theta>0$ the lift
$t^{(r)}_j=\theta(\omega^{(r)}_j)^2+\tau^2/(4\theta)$ satisfies
$\sum_r\lambda_rC_q(\bar p^{(r)},t^{(r)})=\theta Z_q+\tau^2/(4\theta)
\ge\tau\sqrt{Z_q}\ge\mathrm{deficit}_q$ (AM–GM), so $\bar w+t$ is feasible
for $\bar P$, with
$$b_{\min}(\bar P)\le b-\Delta b+\frac4m\sum_r\lambda_r\langle\bar w^{(r)},t^{(r)}\rangle
+\frac2m\sum_r\lambda_r\|t^{(r)}\|^2.$$
Under bounded-conditioning hypotheses ($\tau^2\le K\Delta a$,
$\|\bar w\|_\infty,\|\omega\|_\infty$ bounded, $L$ fixed), optimising
$\theta$ makes the repair cost $O_{L,K}(\Delta a+\Delta b)$: asymmetry
gain is at most a constant multiple of the symmetrization gains. The
constant is not sharp (the constant part $\tau^2/(4\theta)$ of the lift
is paid on all $n=Lm$ coordinates, costing a factor $\sim L$), and
$\tau^2/\Delta a$ blows up exactly when $\bar p$ has tiny entries where
$\delta$ is comparable to $\bar p$ — the ill-conditioned regime where
specialised boundary profiles help most. This bounds the *order* of any
finite gain in well-conditioned regimes; it does not decide its sign.

### 4.3 Exact missing lemma (finite no-gain)

> **ML-REPAIR.** For all $m,L,R$ and all model-B data with optimal
> $w^L,w^R$: $\bar a\cdot b_{\min}(\bar P)\le a\cdot b$, where
> $\bar P$ is the kernel-symmetrized ensemble (same $\lambda,R$),
> $\bar a=a-\Delta a$, $b_{\min}(\bar P)=1+2\Phi(\bar P)/m-2L$.

ML-REPAIR is equivalent to "asymmetry never beats the symmetric optimum
at the same $(m,L,R)$" (one direction is immediate; the other by applying
it to a near-optimal asymmetric certificate). §4.1–4.2 reduce it to a
sharp estimate: repair cost $\le\Delta b+b\Delta a/\bar a$. The deficit
identity shows the obstruction is exactly $C_q(\delta,\omega)$; what is
missing is a right inverse of the covering operator of $\bar P$ on
deficit profiles of that special form, with norm controlled sharply
enough — uniformly as $\bar P$ becomes ill-conditioned and $L$ grows.
Local version: at a symmetric ensemble $P_0$ with antisymmetric direction
$d$, second-order gain occurs iff
$\frac{a_0}{m}\frac{d^2}{d\varepsilon^2}
\big[\Phi(P_0+\varepsilon d)+\Phi(P_0-\varepsilon d)\big]_{\varepsilon=0}
+2mb_0\sum_r\lambda_r\|d^{(r)}\|^2<0$,
when the directional second derivative exists. It need not: $\Phi$ is
nonsmooth at active-set changes (e.g. $m=2,L=1$,
$p=(\tfrac12+\varepsilon,\tfrac12-\varepsilon)$: one-sided second
derivatives of $\Phi$ differ, and $ab=(1+4\varepsilon^2)/(1+4\varepsilon^2)
=1$ exactly — all orders cancel).
Any local proof must use directional/epi-derivatives of the QP value,
including the dual-variable movement term in the envelope formula;
the fixed-$y$ term alone has the wrong sign (§2(ii)).

## 5. Dual obstruction template and its reach

### 5.1 Exact template (any finite parameters)

Put $v=w-1$ (so $v_j=0$ for $j\ge n$); covering becomes
$\sum_r\lambda_r\sum_ip^{(r)}_iv^{(r)}_{q+i}\ge0$ for all $q$, and
$\Phi(P)=n+\min_v\sum_r\lambda_r(\|v^{(r)}\|^2+2\langle1,v^{(r)}\rangle)$,
$b^*=1+(E_L+E_R)/m$ with $E$ the two excesses. For **any** $y_q\ge0$
($0\le q<n$), defining $u^{(r)}_j=\sum_qy_qp^{(r)}_{j-q}$
($p^{(r)}_i:=0$ outside $0\le i<m$) and $\tilde u$ likewise,
$\sum_r\lambda_r\langle u^{(r)},v^{(r)}\rangle\ge0$ on feasible $v$, so
$$E_L\ge-\sum_r\lambda_r\|1-u^{(r)}\|^2,\qquad
b^*\ge1-\frac1m\sum_r\lambda_r\big[\|1-u^{(r)}\|^2+\|1-\tilde u^{(r)}\|^2\big].
\tag{D}$$
This is exact weak duality for the inner QP, valid for every ensemble,
$R$, $\lambda$, $m$, $L$. A dual vector $y^*$ optimal for a *specific*
$P$ certifies $\Phi(P)$ only; it says nothing about other ensembles.

### 5.2 What an explicit $y$ proves

Take $y_0=1+\alpha m$, $y_q=1$ for $q\ge1$ ($\alpha\ge0$): then
$u_j=F_j+\alpha mp_j$ for $j<m$ ($F_j=\sum_{i\le j}p_i$), $u_j=1$ for
$j\ge m$, and expanding (D) over the ensemble gives, with
$I_0=\frac1m\sum_r\lambda_r\sum_k[(1-F^{(r)}_k)^2+(F^{(r)}_{k-1})^2]\le
1-\frac2m(1-a/m)$ (termwise $(1-F_k)^2+F_{k-1}^2\le1-2p_k(1-p_k)$),
$$b^*\ge\frac{2(1-a/m)}m+2\alpha(1-a/m)-2\alpha^2a
\ \xrightarrow{\ \alpha=(1-a/m)/(2a)\ }\ 
ab^*\ge\frac{(1-a/m)^2}2+\frac{2a(1-a/m)}m.$$
So this $y$ proves only $ab\gtrsim1/2$ in the scaling regime — far from
$8/9$. (Continuum heuristic: optimising the spike shape against the worst
density improves the constant to $\tfrac12+\pi^2/32\approx0.808$; not
proved here in discrete form, and still short of $8/9$.) The gap is
structural: one $y$ must deconvolve every kernel in the ensemble
simultaneously ($u^{(r)}\approx1$ for all $r$), while the optimal $y^*$
for a given ensemble is adapted to it (e.g. for the uniform kernel
$y^*_{km}=m$, else $0$, giving $I=0$ exactly; that comb is useless for
kernels with $a$ bounded away from $1$, where (D) loses $\sim L(a-1)$).

### 5.3 Exact missing lemma (floor via one dual vector) and extension question

> **ML-DUAL.** There exists $y=y(m,L,a)\ge0$ such that for **all**
> ensembles $P$ with $a(P)=a$ (any $R,\lambda$),
> $\sum_r\lambda_r[\|1-u^{(r)}\|^2+\|1-\tilde u^{(r)}\|^2]
> \le m\big(1-\frac8{9a}\big)$.

ML-DUAL $\Rightarrow$ $ab\ge8/9$ for model B at those $(m,L)$, uniformly
over the whole kernel class — that uniformity over ensembles is exactly
what a finite-grid LP/QP dual does **not** provide: a grid dual bounds
$\Phi$ at the grid point (or, with rigorous rounding, in a neighbourhood),
and extending it requires the sup over ensembles in ML-DUAL, i.e. a
variational inequality over densities with given $\int\rho^2$, mass, and
support, with reflection pairing. Conversely ML-DUAL may be **false**
even if $ab\ge8/9$ holds: the outer problem $\inf_P ab$ is nonconvex
(bilinear covering), so a minimax gap between $\inf_P$ and
$\sup_y\inf_P$ (D) is possible; §5.2 shows the gap is at least the
distance from $\approx0.81$ to $8/9$ for spike-shaped $y$, but does not
rule out a cleverer $y$ profile (depending on $a$ and $L$). Deciding
ML-DUAL is a self-contained variational problem; it is the precise form
of "does the dual obstruction extend to the whole class".

## 6. Logical relations; what finite numerics could and could not show

- (F) finite no-gain: $\inf_{\text{model B},(m,L,R)}ab
  =\inf_{\text{sym},(m,L,R)}ab$ for all $m,L,R$. Equivalent to ML-REPAIR.
- (B) model-B floor: $ab\ge8/9$ for all model-B certificates.
- (S) symmetric floor: $ab\ge8/9$ for all symmetric certificates.

(B)$\Rightarrow$(S) since symmetric $\subset$ model B.
(F)+(S)$\Rightarrow$(B). (B) is compatible with failure of (F): strict
finite-$m$ gain approaching $8/9$ from above faster than symmetric
certificates — which is what the unverified forum claim
($\gamma\approx0.9428096$ at $m=512$, above $2\sqrt2/3$) would exhibit
if true. An exact rational model-B certificate with $ab<8/9$ would
refute (B) and (F) simultaneously (given (S) is not needed for that
refutation) but, per §7, would still need the model-B lemma proved
before it improves the Sidon constant. A numerical search failing to
beat $8/9$ on a grid refutes nothing beyond the grid unless its dual is
promoted to ML-DUAL. Note also $R$ must be matched in (F): doubling
(§3) means model B at $R$ should be compared with symmetric at $R$ for
ML-REPAIR, but reflection-closed normal form lives at $2R$.

## 7. Audit: model B $\Rightarrow$ Sidon bound (unproved steps)

The Phase 1A §4 derivation edits Hou–Zhao Theorem 2.1 in exactly the two
places symmetry was used. Audited step by step:

1. **Energy** $\sum_r\lambda_r\|u_r\|^2\le1+a(k-1)/H$: symmetry-free,
   verified in Phase 1A §2 (autocorrelation $C_r(d)\ge0$,
   $\sum_dC_r(d)=1$, $C_r(0)$ contributes $a/H$; Sidon gives
   $C_A(d)\le1$ for $d\ne0$). No gap identified beyond inheriting the
   original proof's conventions.
2. **Left covering case:** convex combination of constraints $q,q+1$;
   symmetry-free. Needs the explicit partition of $x\in A$ into
   left/middle/right regimes (by $x$ vs $LH$ and $N-1-x$ vs $LH$) so
   that $x+s$ does not enter the opposite boundary region; this needs
   $LH\ll N$, true for $H\asymp N^{3/4}$ and fixed $L,m$, but the
   partition and boundary cases are not written in Phase 1.
3. **Right covering case:** the load-bearing edit. With $Q_r$ defined as
   reflected $w^{R,(r)}$ on right blocks, the computation must yield
   covering with $\tilde p$ and index $q$ ranging over $0..n$ with tail
   $w^R_j=1$ for $j\ge n$ matching the middle region. Phase 1A asserts
   this "verbatim"; the block-index arithmetic (distance-from-right-end
   $d=N+H-2-(x+s)$, $q$ shifted by $m-1$ relative to the right block
   index, convex combination in the within-block offset, behaviour when
   $x+s$ is in the middle) is **not carried out** in the Phase 1 files.
   This is the main unproved step; an off-by-one here would change the
   right covering family (e.g. $q$-range or $\tilde p$ vs $p$) and hence
   the meaning of any certificate.
4. **Norm identity** $\sum_r\lambda_r\|Q_r\|^2=N+bH-1$: exact *if* left
   blocks, right blocks, and middle partition $J=\{0,\dots,N+H-2\}$
   exactly (lengths $LH$, $LH$, $N+H-1-2LH$), which needs
   $N+H-1\ge2LH$ and the right-block convention of step 3. The $-1$ and
   the factor split of $b$ into left+right excesses check out under
   that partition (§1).
5. **Combine:** Cauchy–Schwarz over $(r,y)$ with weights $\lambda_r$,
   then $k^2\le(N+bH-1)(1+a(k-1)/H)$, optimise
   $H\asymp\sqrt{a/b}\,N^{3/4}$ (multiple of $m$, integer rounding),
   $b>0$ essential. Standard; $O(1)$ absorbs rounding and small $N$.
   Ambient set $\{0,\dots,N-1\}$ vs $\{1,\dots,N\}$ is translation,
   no effect on $F(N)$ up to the same $O(1)$ conventions as the original.

**Conclusion of audit:** no conceptual obstruction found; steps 2–4 are
finite index bookkeeping that must be written and checked (ideally
Lean-checked) before model-B certificates count as Sidon bounds. In
particular the right covering family in the certificate format must be
the one step 3 actually produces.

## 8. Bottom line for Phase 2

- Fixed-$a$ $\Phi$ gain: **proved possible** (§2), product-neutral there.
- Finite product gain vs symmetric at same $(m,L,R)$: **open**;
  equivalent to ML-REPAIR; obstruction priced exactly as
  $C_q(\delta,\omega)$ with gains $\Delta a,\Delta b$ (§4). Reflection
  averaging alone cannot decide it (Phase 1B), and max/quadratic repairs
  are not sharp (§4.2).
- Floor $ab\ge8/9$ for model B: **open**; one-dual-vector route is
  exactly ML-DUAL (§5.3), with explicit $y$ currently reaching only
  $ab\gtrsim1/2$ rigorously here. A grid dual does not extend without
  the uniform variational estimate.
- Model-B lemma: **unproved**, gaps localized to right-end index
  arithmetic and regime partition (§7); must be closed before any
  below-floor certificate implies a Sidon improvement.

Sources: Phase 1A/1B/1C files in this directory; Hou–Zhao framework as
pinned there. No external sources used.
