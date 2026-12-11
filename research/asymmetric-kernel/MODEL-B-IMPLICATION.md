# Front A — Model B gate: two-sided asymmetric Hou–Zhao implies the Sidon bound

**Attack wave Dec 10, 21:47 CST. Verdict: PROVED (written level).**
Model B exactly as pinned in
`phase1-symmetrization.md` §1 (identical to `phase1-framework-pin.md` §4) implies
$F(N)\le \sqrt N+\sqrt{ab}\,N^{1/4}+O(1)$.
**No index correction is needed: there is no model B′.** The right-boundary
step produces exactly the pinned right family
$\sum_r\lambda_r C_q(\tilde p^{(r)},w^{R,(r)})\ge1$, $0\le q\le n$,
with no shift in $q$, no reversal of $w^R$, and the pinned $b$ (the two
sides' excesses averaged, factor $2$ recovered when $w^L=w^R$).

**Certification levels, kept distinct.**

- *Written:* the full proof below. This is the theorem.
- *Lean (core-only, exit 0, standard axioms, zero sorry):*
  `ModelBInterface.lean` in this directory — the exact Nat index arithmetic
  of both boundary cases (floor-division identities, reflection reindex,
  $q$-range, regime partition) and the Rat scalar steps (convex-combination
  covering, $b$ symmetric reduction, norm identity, energy coefficient,
  final bootstrap algebra). It does **not** formalize the full lemma
  (finite-sum convolution/CS/asymptotics over $\mathbb R$ remain written).
- *Computational (exact rational, own code):* `check_model_b.py` verifies
  the covering identities, $Q$-norm identity, and energy inequality on
  exact rational instances across parameter grids, including asymmetric
  kernels and $w^L\ne w^R$. Sanity check of indices, not a proof.

**Referee corrections honoured.** Nothing here claims a floor:
$2\sqrt2/3$ enters only as the comparison number $\gamma<2\sqrt2/3\iff
ab<8/9$; CHO $0.98183$ remains the last refereed record in the source
chain, Umaru Palomar 000029 Lean-verified not peer-reviewed; $C^*$ lower
$0$ is limsup-only and unused; no quadrant/max-share or JCO claim is made.
What this gate settles is solely: *an exact model-B certificate now speaks
about $F(N)$* (at written-proof level), so a certificate with $ab<8/9$
would give $F(N)\le\sqrt N+\gamma N^{1/4}+O(1)$ with
$\gamma<2\sqrt2/3$. Whether such a certificate exists is untouched.

## 1. Statement pinned

$F(N)$ = maximum cardinality of a Sidon subset of $\{0,\dots,N-1\}$,
Sidon meaning all pair sums $x+y$ ($x\le y$) distinct (equivalently,
positive differences distinct; only the ordered-difference consequence in
§3.1 is used, proved there from the sum definition).

Fix integers $m,L,R\ge1$, $n=Lm$. Data:

- $\lambda_r\ge0$, $\sum_r\lambda_r=1$;
- kernels $p^{(r)}\in\mathbb R^m$, $p^{(r)}_i\ge0$, $\sum_i p^{(r)}_i=1$
  (**no symmetry assumed**), $\tilde p^{(r)}_i:=p^{(r)}_{m-1-i}$;
- boundary vectors $w^{L,(r)},w^{R,(r)}\in\mathbb R^n$ (no sign
  constraint), extended by $w^{L,(r)}_j=w^{R,(r)}_j=1$ for $j\ge n$;
- covering on both sides, $C_q(p,w):=\sum_{i=0}^{m-1}p_iw_{q+i}$:
  $$\sum_r\lambda_r C_q\big(p^{(r)},w^{L,(r)}\big)\ge1,\qquad
    \sum_r\lambda_r C_q\big(\tilde p^{(r)},w^{R,(r)}\big)\ge1
    \qquad(0\le q\le n); \tag{1L,1R}$$
- $$a:=m\sum_r\lambda_r\sum_i\big(p^{(r)}_i\big)^2,\qquad
    b:=1+\frac1m\sum_r\lambda_r\Big[\sum_{j<n}\big((w^{L,(r)}_j)^2-1\big)
    +\sum_{j<n}\big((w^{R,(r)}_j)^2-1\big)\Big]>0. \tag{2,3}$$

**Theorem (model B).** Under (1L), (1R), $b>0$:
$F(N)\le\sqrt N+\sqrt{ab}\,N^{1/4}+O(1)$ as $N\to\infty$, i.e. there is
$C$ depending only on the certificate such that
$F(N)\le\sqrt N+\sqrt{ab}\,N^{1/4}+C$ for all $N\ge1$.

Note $a>0$ (probability kernels), in fact $a\ge1$ by Cauchy–Schwarz, but
only $a>0$ is used. The $q=n$ constraints are automatic equalities
(all tail values $1$, $\sum_i p_i=\sum_r\lambda_r=1$); the nontrivial
range is $0\le q\le n-1$ on each side. Keeping $q\le n$ as pinned is
harmless and is exactly the range the right case touches (§3.2).

## 2. Symmetry audit — every step of Lemma 2.1 checked

| Proof step | Symmetry used in symmetric Lemma 2.1? | Model B replacement |
|---|---|---|
| Energy $\sum_r\lambda_r\\|u_r\\|^2\le1+a(k-1)/H$ | No ($C_r$ evenness not needed; only $C_r\ge0$, $\sum_dC_r(d)=1$) | Unchanged, §3.1 |
| Left covering case | No | Unchanged with $w^L$, §3.2 |
| Right covering case | **Yes** — reflection + $p=\tilde p$ | Reflected kernel $\tilde p$ against own profile $w^R$; hypothesis (1R) is exactly what the computation produces, §3.2 |
| $\\|Q_r\\|^2$ / factor $2$ in $b$ | **Yes** — same $w$ both ends | Two profiles; excesses add, $b$ as in (3), §3.3 |
| Cauchy–Schwarz, combine, $H$ choice, bootstrap | No | Unchanged, §3.4–3.5 |

These are the only two load-bearing uses (agreeing with
`phase1-framework-pin.md` §2), and both are discharged by the pinned
model-B data. No other step secretly uses $p_i=p_{m-1-i}$: in particular
the autocorrelation $C_r(d)=\sum_sK_sK_{s+d}$ needs neither evenness nor
symmetry, only $K\ge0$ and $\sum_sK_s=1$.

## 3. Proof

Let $A\subseteq\{0,\dots,N-1\}$ Sidon, $k=|A|$ (take $k=F(N)$ at the end).
Let $h\ge1$ an integer to be chosen (§3.5), $H=mh$. Assume
$$N\ge 2LH \tag{$\ast$}$$
(small $N$ absorbed into $O(1)$ in §3.5). Block kernel, for
$s=ih+u$, $0\le i<m$, $0\le u<h$:
$$K^{(r)}_s:=\frac{p^{(r)}_i}{h},\qquad K^{(r)}_s:=0\ \text{outside }0\le s<H,$$
so $K^{(r)}\ge0$, $\sum_sK^{(r)}_s=1$. Smoothed indicator on
$J=\{0,\dots,N+H-2\}$ ($|J|=N+H-1$):
$u_r(y):=\sum_{x\in A}K^{(r)}_{y-x}$.
Boundary weight $Q_r$ on $J$, anchored at both ends:
$$
Q_r(y):=
\begin{cases}
w^{L,(r)}_{\lfloor y/h\rfloor}, & y<LH,\\[2pt]
w^{R,(r)}_{\lfloor (N+H-2-y)/h\rfloor}, & N+H-2-y<LH,\\[2pt]
1, & \text{otherwise.}
\end{cases}
$$
The two boundary regions are disjoint under $(\ast)$: $y\le LH-1$ and
$N+H-2-y\le LH-1$ would give $N+H\le2LH$, contradicting $N\ge2LH$,
$H\ge1$. (This anchoring — right block $j$ = points at distance
$d=N+H-2-y\in[jh,(j+1)h)$ from the right end of $J$ — is part of the
proof, not of the hypotheses; it is the choice that makes (1R) come out
unshifted, verified index-by-index below.)

### 3.1 Energy (symmetry-free)

With $C_r(d):=\sum_sK^{(r)}_sK^{(r)}_{s+d}\ge0$ ($d\in\mathbb Z$),
$\sum_dC_r(d)=\big(\sum_sK^{(r)}_s\big)^2=1$, and
$C_r(0)=\sum_s(K^{(r)}_s)^2=\frac1h\sum_i(p^{(r)}_i)^2$:
$$\|u_r\|^2=\sum_{x,x'\in A}\sum_yK^{(r)}_{y-x}K^{(r)}_{y-x'}
=\sum_{x,x'\in A}C_r(x'-x).$$
Ordered nonzero differences of a Sidon set are distinct: if
$x'-x=z'-z\ne0$ then $x+z'=x'+z$; Sidon forces
$\{x,z'\}=\{x',z\}$ as multisets, and the matching $x=x',z'=z$ gives
difference $0$, so $x=z$, $z'=x'$. Hence each $d\ne0$ occurs at most once
among off-diagonal pairs, and since $C_r\ge0$,
$$\|u_r\|^2\le kC_r(0)+\sum_{d\ne0}C_r(d)=1+(k-1)C_r(0).$$
Averaging, using $\sum_r\lambda_rC_r(0)=\frac1h\sum_r\lambda_r\sum_i
(p^{(r)}_i)^2=a/(mh)=a/H$:
$$\sum_r\lambda_r\|u_r\|^2\le1+\frac{a(k-1)}H. \tag{4}$$

### 3.2 Covering claim — exact indices, both ends

**Claim.** For every $x\in\{0,\dots,N-1\}$,
$S(x):=\sum_r\lambda_r\sum_{s=0}^{H-1}K^{(r)}_sQ_r(x+s)\ge1$.
(Note $x+s\in J$ always.) Partition by $(\ast)$:
case 1, $x\le N-LH-1$; case 2, $x\ge N-LH$, which under $(\ast)$ gives
$x\ge LH$. Every $x$ is in exactly one case.

*Case 1 (left/middle).* $x+s\le N+H-LH-2$, so $x+s$ is never in the right
region, and $Q_r(x+s)=w^{L,(r),\mathrm{ext}}_{\lfloor(x+s)/h\rfloor}$:
if $x+s<LH$ this is the left branch; else $\lfloor(x+s)/h\rfloor\ge n$
and the extension value $1$ matches the middle branch.
Write $x=qh+t$, $0\le t<h$, $q=\lfloor x/h\rfloor\ge0$ arbitrary.
For $s=ih+u$: $\lfloor(x+s)/h\rfloor=q+i$ if $t+u<h$ ($h-t$ values of
$u$), $q+i+1$ if $t+u\ge h$ ($t$ values). Hence
$$S(x)=\Big(1-\frac th\Big)L_q+\frac thL_{q+1},\qquad
L_q:=\sum_r\lambda_rC_q\big(p^{(r)},w^{L,(r)}\big).$$
$L_q\ge1$ for all $q\ge0$: by (1L) for $q\le n$, and for $q\ge n$ every
$w^{L}_{q+i}=1$ so $L_q=1$ exactly. Thus $S(x)\ge1$, a convex
combination. $\square$

*Case 2 (right).* $x\ge LH$, so $x+s$ is never in the left region, and
with $d=N+H-2-(x+s)$, $Q_r(x+s)=w^{R,(r),\mathrm{ext}}_{\lfloor d/h\rfloor}$
(right branch if $d<LH$; else $\lfloor d/h\rfloor\ge n$, extension value
$1$ = middle branch). Put $x':=N-1-x$; case 2 gives $0\le x'\le LH-1=nh-1$.
Then $d=H-1+x'-s$. Write $x'=qh+t$, $0\le t<h$; then
$q=\lfloor x'/h\rfloor\le n-1$. For $s=ih+u$:
$$d=(m+q-i-1)h+(h-1+t-u),$$
and $\lfloor d/h\rfloor=m+q-i$ if $u<t$ ($t$ values of $u$; remainder
$t-1-u<h$), $=m+q-1-i$ if $u\ge t$ ($h-t$ values; remainder
$h-1+t-u<h$). Hence, per $r$,
$$\sum_sK^{(r)}_sQ_r(x+s)
=\sum_{i=0}^{m-1}p^{(r)}_i\Big[\frac th\,w^{R,(r)}_{q+m-i}
+\frac{h-t}h\,w^{R,(r)}_{q+m-1-i}\Big].$$
Reindex $j=m-1-i$, so $p^{(r)}_i=p^{(r)}_{m-1-j}=\tilde p^{(r)}_j$,
$q+m-i=q+1+j$, $q+m-1-i=q+j$:
$$S(x)=\frac{h-t}hR_q+\frac thR_{q+1},\qquad
R_q:=\sum_r\lambda_rC_q\big(\tilde p^{(r)},w^{R,(r)}\big),$$
with $0\le q\le n-1$, so $q,q+1\in[0,n]$ and (1R) gives
$R_q,R_{q+1}\ge1$. Thus $S(x)\ge1$. $\square$

This is the gate computation: the reflected kernel and the unshifted
$q,q+1$ convex combination are *forced* by the block arithmetic; (1R) as
pinned is precisely the needed hypothesis — neither stronger (no cross
terms $C_q(p,w^R)$, $C_q(\tilde p,w^L)$ appear) nor weaker (both
$R_q,R_{q+1}$ for $q\le n-1$ are attained, e.g. $t=0$ gives $S=R_q$).

### 3.3 Norm of $Q$ — the $b$ formula

$J$ partitions into left region ($LH$ points: block $j\in[0,n)$ is
$y\in[jh,(j+1)h)$, $Q_r=w^{L,(r)}_j$, $h$ points each), right region
($LH$ points: block $j$ is $d\in[jh,(j+1)h)$, $Q_r=w^{R,(r)}_j$), and
middle ($N+H-1-2LH$ points, $Q_r=1$). So
$$\sum_r\lambda_r\|Q_r\|^2
=N+H-1-2LH+h\sum_r\lambda_r\Big[\sum_{j<n}(w^{L,(r)}_j)^2
+\sum_{j<n}(w^{R,(r)}_j)^2\Big]=N+bH-1, \tag{5}$$
since $bH=H+\frac Hm\sum_r\lambda_r[\,\sum_j((w^L_j)^2-1)
+\sum_j((w^R_j)^2-1)]$ with $H/m=h$ and
$h\sum_r\lambda_r\cdot2n=2hLm=2LH$ (using $\sum_r\lambda_r=1$).
The factor $2$ of Lemma 2.1 is the special case $w^L=w^R=w$:
$b=1+\frac1m\cdot2\sum_r\lambda_r\sum_j(w_j^2-1)
=1+2\big(\frac1m\sum_r\lambda_r\sum_jw_j^2-L\big)$. ✓

### 3.4 Cauchy–Schwarz and combination

Summing the Claim over $x\in A$ and swapping finite sums,
$k\le\sum_r\lambda_r\langle Q_r,u_r\rangle$. Weighted Cauchy–Schwarz
(concatenate $\sqrt{\lambda_r}Q_r$, $\sqrt{\lambda_r}u_r$; $\lambda_r\ge0$)
with (4), (5):
$$k^2\le(N+bH-1)\Big(1+\frac{a(k-1)}H\Big). \tag{6}$$

### 3.5 Choice of $H$ and bootstrap

A priori: positive differences of $A$ are distinct elements of
$\{1,\dots,N-1\}$, so $k(k-1)/2\le N-1$ and $k\le1+\sqrt{2N}$.
Choose $h=\big\lceil\sqrt{a/b}\,N^{3/4}/m\big\rceil$, so
$\sqrt{a/b}\,N^{3/4}\le H\le\sqrt{a/b}\,N^{3/4}+m$.
Condition $(\ast)$ holds once $N^{1/4}\ge4L\sqrt{a/b}$ and $N\ge4Lm$
(then $2LH\le2L\sqrt{a/b}N^{3/4}+2Lm\le N/2+N/2$); fix such an $N_0$
depending only on the certificate and assume $N\ge N_0$.
From (6), both factors being nonnegative and
$1+a(k-1)/H\le1+ak/H$:
$$k^2\le(N+bH)\Big(1+\frac{ak}H\Big)=N+\frac{akN}H+bH+abk
\le N+\gamma kN^{1/4}+\gamma N^{3/4}+C_1\sqrt N+C_2,$$
where $\gamma=\sqrt{ab}$, using $aN/H\le aN/(\sqrt{a/b}N^{3/4})
=\gamma N^{1/4}$, $bH\le\gamma N^{3/4}+bm$, and
$abk\le ab(1+\sqrt2\sqrt N)$; $C_1=ab\sqrt2$, $C_2=bm+ab$.
Write $s=\sqrt N$, $t=N^{1/4}$ (so $N^{3/4}=ts$, $N=s^2$):
$(k-s)(k+s)=k^2-s^2\le\gamma t(k+s)+C_1s+C_2$, i.e. with
$\delta:=k-s-\gamma t$,
$$\delta(k+s)\le C_1s+C_2.$$
If $\delta>C_1+C_2$ then $\delta(k+s)>(C_1+C_2)(k+s)\ge C_1s+C_2$
(since $k\ge0$, $s\ge1$, $C_1,C_2\ge0$: $(C_1+C_2)(k+s)-(C_1s+C_2)
=C_1k+C_2(k+s-1)\ge0$), contradiction. Hence
$k\le\sqrt N+\gamma N^{1/4}+C_1+C_2$ for $N\ge N_0$.
For $N<N_0$, $k\le1+\sqrt{2N}\le\sqrt N+\gamma N^{1/4}
+1+(\sqrt2-1)\sqrt{N_0}$. Taking $C$ the max of the two constants and
$A$ extremal gives the theorem. $\blacksquare$

## 4. Consequences and non-consequences

1. **Asymmetric certificates now speak about $F(N)$** (written level).
   Any exact rational model-B certificate — $p^{(r)}$ asymmetric allowed,
   $w^L\ne w^R$ allowed — satisfying (1L), (1R), $b>0$ yields
   $F(N)\le\sqrt N+\sqrt{ab}N^{1/4}+O(1)$. In particular $ab<8/9$ would
   beat $2\sqrt2/3$ for Erdős #30's constant, and $ab<(0.98183)^2$ would
   beat the last refereed record (CHO) — subject to the usual
   certification/publication gate, and to this proof being checked
   (written + Lean interface + exact finite checks here; full Lean
   formalization of the lemma is still open, as it is for symmetric
   Lemma 2.1).
2. **No floor is proved or refuted.** Existence of a model-B certificate
   with $ab<8/9$, finite-$(m,L,R)$ gain vs symmetric (ML-REPAIR), and the
   model-B floor $ab\ge8/9$ (ML-DUAL) all remain open exactly as in
   `phase2-analytic.md`. Symmetrization still fails (cross terms,
   `phase1-symmetrization.md` §3) — that failure is about converting
   certificates, not about their validity, and is now moot for validity:
   no conversion is needed.
3. **Search validity.** Phase-2 numerics over model B
   (`phase2-search/model_b.py`) optimize the right feasible set: both
   covering families, $b$ averaging both sides. (One-sided model A
   remains spurious, $\inf\gamma=0$.) A float optimum below $2\sqrt2/3$
   would still need exact rational certification of (1L), (1R), $b>0$,
   $ab<8/9$ before it counts.
4. **What flips next.** The gate moves from "does model B imply the
   bound?" (closed, written) to the certificate question: exhibit exact
   model-B data with $ab<8/9$, or prove ML-REPAIR/ML-DUAL. The
   reflection-closed doubling normal form and the cross-term deficit
   pricing from Phase 1B/2B are the tools on the obstruction side;
   joint kernel+boundary asymmetry is the only region that can help
   (common-boundary and symmetric-kernel symmetrizations still hold).

## 5. Files in this staging directory

- `MODEL-B-IMPLICATION.md` — this proof.
- `ModelBInterface.lean` — core-only Lean interface lemmas (index
  arithmetic + Rat scalar steps), exit 0, standard axioms, zero sorry.
  Scope stated in its header; not the full lemma.
- `verify.sh` — reruns the Lean check + axiom audit + escape scan.
- `check_model_b.py` — exact-rational finite checks of the covering
  identities (both cases, all $x$), $Q$-norm identity (5), and energy
  inequality (4) on Sidon instances with asymmetric data. Computational
  evidence for the indices only.
