# Front 2 — Combined certificate: asymmetric cross-term deficit priced by ML/OWN
## Leapfrog-on-a-leapfrog (Sven, Dec 10 2026) · Erdős #30 Sidon

**Status labels.** [DESIGN] = proposed proof architecture, conditional.
[EXACT] = proved here / in cited Phase 1–2 files by direct algebra.
[INPUT] = assumed hypothesis, stated with quantifiers, not proved.
[TO-PROVE] = named lemma with exact statement, open.
No LP was run, no D-term re-derived, **no new Sidon bound is claimed**.
One small Lean interface lemma (scalar ε-arithmetic only) is checked
separately (`Interface.lean`, core Lean, zero sorry); it proves no
mathematics beyond the final subtraction.

**Inputs consumed.** Phase 1 verdict
(`asymmetric-kernel/phase1-symmetrization.md`,
`phase1-framework-pin.md`, `phase2-analytic.md`): reflection-averaging
fails in general; exact breaking constraint = covering inequality,
bilinear in (kernel, boundary); averaged covering value
$\frac14(L_q+R_q+X_q+Y_q)$ with uncontrolled cross terms; fixed-$\gamma$
feasible set of the two-sided model B is not convex (exact
counterexample at $\gamma=1$); reflection invariance and objective
invariance hold in model B; $a,b$ each weakly improve under averaging;
one-sided relaxation is spurious ($\inf\gamma=0$); symmetrization holds
iff one asymmetry is absent (common boundary, or symmetric kernel).
ML/OWN context (`d-term/spec-reduction/SPEC-REDUCTION.md`,
`d-term/bulk-extension/BULK-EXTENSION.md`): three-defect identity,
$D$ = missing short differences, $V$ exactly tight
($v_N\to 1-2\sqrt2/3$ on profile class), saturation forces
$d_N:=N^{1/4}D_N\to0$; bulk/first-moment/qualitative tests cannot
produce a $D$-gap; missing input is a quantitative joint-ownership /
short-pair deficit at $\sqrt N$ scale (ML). Front 3 (complete):
$C^*=\limsup (F(N)-\sqrt N)/N^{1/4}\in[0,\,2\sqrt2/3]$, no positive
lower coefficient known; nothing squeezes $\varepsilon$ from below.

**Correction carried in.** Phase 2B §1 corrects Phase 1B §2:
$\Delta b=\frac{2}{m}\sum_r\lambda_r\|\omega^{(r)}\|^2$ (not
$\frac1{4m}\sum\|\cdot\|^2$), where $\omega=(w^L-w^R)/2$. All formulas
below use the corrected version.

---

## 0. The design in one paragraph

Do **not** symmetrize the asymmetric certificate and do **not** ask
ML/OWN for a uniform scalar $D$-gap. Instead: take a feasible model-B
parent certificate near the floor; its reflection-average
$(\bar p,\bar w)$ is a *symmetric relaxed certificate* whose objective
$\bar\gamma=\sqrt{\bar a\bar b}$ sits **below** the parent by an exact
gain $G\ge0$ (the $\Delta a,\Delta b$ improvements), and whose only
defect is the covering-deficit profile $e_q\ge0$ — exactly the
cross-term profile $[\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})]_+$
that Phase 1 isolated. In the Hou–Zhao proof, covering is not used
pointwise for its own sake: a deficit $e_q$ costs $e_q$ per point of
$A$ in boundary block $q$, while missing short differences pay back
the normalized defect $d_N^{(\bar K)}(A)$ through the energy slack.
So the relaxed certificate is valid *for a given $A$* at effective
coefficient $\bar\gamma+\mathrm{Loss}_N(A,e)-d_N^{(\bar K)}(A)$.
Near-extremal $A$ are profile-tight (inverse completeness), so
$\mathrm{Loss}_N$ is priced against the renewal endpoint profile, not
against a worst-case point mass. The combined hypothesis is then a
**joint** statement — endpoint concentration where $e$ is large forces
missing short differences — which is strictly weaker than scalar ML
and strictly weaker than an asymmetric certificate below the floor.
That joint statement is the bridge. The non-convexity Phase 1 found
is the feature being priced, not an obstacle being repaired.

Two structural advantages, stated now because they shape the table in
§3: (i) the model-B lemma (model B $\Rightarrow$ Sidon bound, still
unproved, Phase 2B §7) is **not needed** — the parent is used only
algebraically, to produce $(\bar p,\bar w,e,G)$; the Sidon-facing
object is the symmetric relaxed certificate. (ii) No sign choice is
available or needed: $e,G$ and the payment are all reflection-even
(§4.2), so the design never asks ownership data for an odd quantity
it cannot supply.

---

## 1. Objects [EXACT definitions]

Fix integers $R,m,L\ge1$, $n=Lm$. A **parent** is model-B data
$\mathcal P=(\lambda,p^{(r)},w^{L,(r)},w^{R,(r)})_{r\le R}$:
$\lambda$ in the simplex, $p^{(r)}$ probability vectors (not assumed
symmetric), $w^{L,(r)},w^{R,(r)}\in\mathbb R^n$ tail-extended by $1$,
feasible:
$$\sum_r\lambda_rC_q(p^{(r)},w^{L,(r)})\ge1,\qquad
  \sum_r\lambda_rC_q(\tilde p^{(r)},w^{R,(r)})\ge1
  \qquad(0\le q\le n),$$
$C_q(p,w)=\sum_{i=0}^{m-1}p_iw_{q+i}$, $\tilde p_i=p_{m-1-i}$;
$a=m\sum_r\lambda_r\|p^{(r)}\|^2$,
$b=1+\frac1m\sum_r\lambda_r[\|w^{L,(r)}\|^2-n+\|w^{R,(r)}\|^2-n]>0$,
$\gamma_{\mathcal P}=\sqrt{ab}$,
$\tau_{\mathcal P}:=\gamma_{\mathcal P}-2\sqrt2/3$ (signed distance
to floor; $\tau$ may be negative only if asymmetry alone already
wins, in which case this design is unnecessary).

**Symmetrization.** Per $r$: $\bar p^{(r)}=\frac12(p^{(r)}+\tilde
p^{(r)})$, $\delta^{(r)}=\frac12(p^{(r)}-\tilde p^{(r)})$,
$\bar w^{(r)}=\frac12(w^{L,(r)}+w^{R,(r)})$,
$\omega^{(r)}=\frac12(w^{L,(r)}-w^{R,(r)})$ (tail $0$). Exact
identities (Phase 1B §2, Phase 2B §1, §4.1):
$$\bar a=a-\Delta a,\quad \Delta a=m\sum_r\lambda_r\|\delta^{(r)}\|^2\ge0;$$
$$\bar b=b-\Delta b,\quad \Delta b=\tfrac2m\sum_r\lambda_r\|\omega^{(r)}\|^2\ge0;$$
$$\sum_r\lambda_rC_q(\bar p^{(r)},\bar w^{(r)})
   =\tfrac12(L_q+R_q)-\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)}),$$
$L_q,R_q\ge1$ the parent's two covering values.

**Gain and deficit profile.**
$$G_{\mathcal P}:=\gamma_{\mathcal P}-\sqrt{\bar a\bar b}\ \ge0,
\qquad
G_{\mathcal P}=\frac{b\Delta a+a\Delta b-\Delta a\Delta b}
                     {\gamma_{\mathcal P}+\sqrt{\bar a\bar b}}
\ \ (\bar b>0),$$
$$e_q:=\Big[1-\sum_r\lambda_rC_q(\bar p^{(r)},\bar w^{(r)})\Big]_+
\ \le\ \Big[\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})\Big]_+
\ \le\ \sqrt{\Delta a\,\Delta b/2}\qquad(0\le q\le n),$$
$e_q=0$ for $q\ge n$ up to the tail convention. $e\equiv0$ iff
$(\bar p,\bar w)$ is a genuine symmetric Hou–Zhao certificate.

**Loss and payment, per Sidon set.** For Sidon $A\subseteq[1,N]$,
$k=|A|$, $c_N(A)=(k-\sqrt N)/N^{1/4}$, $H\asymp N^{3/4}$ the Hou–Zhao
smoothing scale for $(\bar p,\bar w)$, block index $q_L(x)$ = index
of the left boundary block containing $x$ (resp. $q_R(x)$ from the
right end; $e$ is the same profile at both ends by symmetry):
$$\mathrm{Loss}_N(A,e):=N^{-1/4}\sum_{x\in A}
   \big(e_{q_L(x)}+e_{q_R(x)}\big)\quad\text{(terms }0\text{ outside
   boundary strips)},$$
$$d_N^{(\bar K)}(A):=N^{1/4}\sum_{d\ge1,\ d\notin\Delta(A)}
   C_{\bar K}(d),$$
$C_{\bar K}$ the autocorrelation of the symmetrized kernel system
(the general-kernel $D$ of the three-defect identity, re-pinned to
$\bar K$ — *not* the boxcar $D$ of the D-term spec; cf. its §1
warning that $D$ moves with the kernel system).
$L_0(e):=\sup\{\limsup_N\mathrm{Loss}_N(A_N,e): (A_N)
\text{ profile-tight}\}$, profile-tight = profile class
$\mathcal P$ of the D-term spec (renewal endpoints, middle
uniformity), intersected with $c_N$ bounded below near the floor.

---

## 2. (a) Bridge lemma — exact statement

> **Bridge Lemma (combined certificate) [DESIGN, conditional].**
> Let $\mathcal P$ be a feasible model-B parent with $\bar b>0$,
> gain $G=G_{\mathcal P}$, deficit profile $e$, $\tau=\tau_{\mathcal P}$,
> $L_0=L_0(e)$ as in §1. Assume:
>
> **(H1) Relaxed-certificate interface [TO-PROVE].** For every
> Sidon $A\subseteq[1,N]$,
> $$c_N(A)\ \le\ \sqrt{\bar a\bar b}\ +\ \mathrm{Loss}_N(A,e)
> \ -\ d_N^{(\bar K)}(A)\ +\ o(1)\qquad(N\to\infty),$$
> $o(1)$ depending on the certificate $(\bar p,\bar w)$ only.
> (Covering deficit charged per boundary point; missing-difference
> slack credited through the energy inequality. This is an edit of
> the Hou–Zhao proof + three-defect identity, not yet written.)
>
> **(H2) Quantitative dichotomy [INPUT from D-term side].**
> There exists $\kappa_1>0$ such that every Sidon sequence with
> $\limsup c_N>2\sqrt2/3-\kappa_1$ has a profile-tight subsequence
> (equivalently: non-profile-tight $\Rightarrow$
> $c_N\le2\sqrt2/3-\kappa_1+o(1)$, via $V$-excess over its exact
> tight value). Inverse completeness at written level supplies the
> qualitative form; the quantitative $\kappa_1$ is not yet extracted.
>
> **(H3) Joint concentration–ownership payment [INPUT, the new
> ML/OWN ask].** There exists $\delta_{\mathrm{dir}}>0$ such that
> for every profile-tight Sidon sequence $(A_N)$,
> $$\liminf_{N\to\infty}\Big[\,d_N^{(\bar K)}(A_N)
> \ +\ \big(L_0-\mathrm{Loss}_N(A_N,e)\big)\Big]
> \ \ge\ \delta_{\mathrm{dir}}.$$
>
> **Conclusion.** If moreover
> $$G-\tau-L_0+\delta_{\mathrm{dir}}\ >\ 0,$$
> then with the explicit
> $$\boxed{\ \varepsilon
> =\tfrac12\min\big\{\kappa_1,\;
> G-\tau-L_0+\delta_{\mathrm{dir}}\big\}\ >\ 0\ }$$
> every integer Sidon $A\subseteq[1,N]$ satisfies
> $|A|\le\sqrt N+(2\sqrt2/3-\varepsilon)N^{1/4}$ for all
> sufficiently large $N$.

*Derivation of the conclusion from (H1)–(H3) [EXACT algebra].*
Non-profile-tight: (H2). Profile-tight: by (H1) and
$\sqrt{\bar a\bar b}=\gamma_{\mathcal P}-G=2\sqrt2/3+\tau-G$,
$$c_N\le 2\sqrt2/3+\tau-G+\mathrm{Loss}_N-d_N^{(\bar K)}+o(1),$$
and (H3) gives
$\limsup(\mathrm{Loss}_N-d_N^{(\bar K)})\le L_0-\delta_{\mathrm{dir}}$,
so $\limsup c_N\le2\sqrt2/3-(G-\tau-L_0+\delta_{\mathrm{dir}})$.
The factor $\frac12$ absorbs the $o(1)$. ∎ (This scalar step, and
only it, is the Lean-checked interface lemma.)

**$\varepsilon$ dependence, read off.** $\varepsilon$ is bought by
four separately-owned quantities: asymmetric gain $G$ (Phase 1
algebra, exact given a parent), parent suboptimality $\tau$
(asymmetric search / floor question), profile-priced covering loss
$L_0$ (cross-term profile against renewal mass), and joint ownership
payment $\delta_{\mathrm{dir}}$ (ML/OWN). Front 3 guarantees no
lower-bound squeeze on the sum: $C^*\ge0$ is the only floor-side
constraint, so $\varepsilon$ up to $\approx0.94$ is not excluded by
known constructions; the binding constraints are the four terms
above, all internal to the proof.

**Parent-sequence form.** Nothing requires one parent: a sequence
$\mathcal P_j$ with $\tau_j\to\tau_\infty$ (e.g. $\tau_j\to0$ if the
model-B infimum is the floor), $G_j\to G_\infty$,
$L_0(e^{(j)})\to L_\infty$, and (H3) uniform in $j$ with
$\delta_{\mathrm{dir}}$ independent of $j$, gives the same conclusion
with $(G,\tau,L_0)$ replaced by their limits, provided the $o(1)$ in
(H1) is controlled along the sequence (fixed $L$, or
$e^{(j)}$ uniformly $\varphi$-integrable; see §4.1). Existence of
such a parent sequence is **not** asserted here and no LP is run to
find one (that is the asymmetric burner's lane).

---

## 3. (b) Crossed vs still-to-prove

Clone inherits the plan, never the status. Per bridge component:

| Component | Status | Source / owner |
|---|---|---|
| Model-B pin; reflection invariance; objective invariance | **Crossed** [EXACT, written] | Phase 1A §4, 1B §2 |
| $\Delta a,\Delta b$ improvement identities (corrected $\Delta b$) | **Crossed** [EXACT] | Phase 1B §2 + Phase 2B §1 correction |
| Deficit identity $e_q\le[\sum\lambda C_q(\delta,\omega)]_+\le\sqrt{\Delta a\Delta b/2}$ | **Crossed** [EXACT] | Phase 2B §4.1 |
| Gain formula $G=(b\Delta a+a\Delta b-\Delta a\Delta b)/(\gamma+\bar\gamma)$ | **Crossed** [EXACT, §1 here] | algebra from $\Delta a,\Delta b$ |
| Symmetrization subcases ($\delta=0$ or $\omega=0\Rightarrow e=0$) | **Crossed** [EXACT] | Phase 1B §5 |
| One-sided model excluded; two-sided is the model | **Crossed** | Phase 1B §4 ($\inf\gamma=0$ spurious) |
| Model-B $\Rightarrow$ Sidon lemma | **Not needed** for this design (parent is algebraic only); still open in its own lane | Phase 2B §7 audit |
| (H1) relaxed interface: $c_N\le\bar\gamma+\mathrm{Loss}_N-d_N^{(\bar K)}+o(1)$ | **To prove** — edit of Hou–Zhao proof (covering charged per point) + three-defect energy slack for kernel $\bar K$; index bookkeeping at both ends | new; closest existing: three-defect identity (boxcar-pinned, must re-pin), Hou–Zhao scope §3 |
| $L_0(e)$ identification: $\mathrm{Loss}_N\to\int e\,\varphi$ (both ends, $\varphi$ renewal density, $t=q/m$) | **To prove** — profile convergence of boundary block masses; until then $L_0$ is the abstract limsup sup of §1, which is exact but not computable | inverse-profile inputs (written) |
| (H2) quantitative dichotomy $\kappa_1>0$ | **To prove / extract** — qualitative inverse completeness is written-level; quantitative $V$-excess modulus is not | D-term side |
| (H3) joint payment $\delta_{\mathrm{dir}}>0$ | **To prove — the ML/OWN ask, weakened form** (see §6). Must supply: scale ($d_N$ and $\mathrm{Loss}_N$ both $O(1)$ in coefficient units), sign ($d_N\ge0$ credited, concentration where $e$ large debited), parity (even; no odd statistic), and the correlation (small $d_N\Rightarrow\mathrm{Loss}_N\le L_0-\delta_{\mathrm{dir}}$) | ML/OWN |
| Parent sequence with $G-\tau-L_0$ controlled (ideally $>-\delta_{\mathrm{dir}}$) | **To supply** — asymmetric search lane; a verified rational parent is a finite check, but its $G,L_0$ must be reported, not just $\gamma$ | asymmetric burner (no LP here) |
| Symmetric floor $\bar\gamma\ge2\sqrt2/3$ for feasible symmetric certs | **Not assumed** in the bridge; used only in §4.3 consistency check, labelled conditional there | open (Phase 2B §6, statement (S)) |

What ML/OWN must supply, precisely: not $\liminf d_N\ge\delta$
(scalar ML), but the joint lower bound (H3) for the *specific*
profile $e$ of the chosen parent, at coefficient scale, with the
correlation direction above. What Phase 1 supplies: the exact
$e$–$G$ tradeoff surface ($e$ second-order in asymmetry,
$G$ first-order in $\Delta a,\Delta b$), so the ask on ML/OWN is
priced before it is made: $\delta_{\mathrm{dir}}$ need only exceed
$\tau+L_0-G$, a number computable from any candidate parent.

---

## 4. (c) Scaling / parity / convexity consistency checks [EXACT]

### 4.1 Scaling — all four terms live in coefficient units

$H\asymp N^{3/4}$; boundary strip width $LH$; profile-tight endpoint
mass in the strip is $\Theta(N^{1/4})$ (cluster mass
$\alpha=1/\sqrt2$ per end in the thin strip, renewal mass
$\sim\sqrt2\,L$ over the full strip). Hence
$\mathrm{Loss}_N=N^{-1/4}\cdot\Theta(N^{1/4})\cdot O(\|e\|_\infty)
=O(1)$ for fixed $L$ and bounded $e$; and
$d_N^{(\bar K)}=N^{1/4}\cdot(\text{missing weight})$, missing weight
$\Theta(N^{-1/4})$ iff weighted missing count below $H$ is
$\Theta(\sqrt N)$ — exactly the ML scale. $G,\tau$ are $O(1)$
certificate quantities ($\Delta a,\Delta b=O(1)$ for continuum
asymmetric densities; $e_q=O(1)$ in $t=q/m$). No term is at the
wrong scale; the tradeoff $G-\tau-L_0+\delta_{\mathrm{dir}}$ is a
genuine $O(1)$ competition, not an asymptotic mismatch. **Flag:**
$L_0$ can grow with $L$ (renewal mass $\sim\sqrt2L$) unless $e(t)$
decays in $t$; parent sequences must keep $L$ fixed or
$e\in L^1(\varphi\,dt)$ uniformly. This is the same $L$-cost that
made the quadratic-lift repair non-sharp in Phase 2B §4.2, now
visible as a hypothesis on the parent rather than hidden in a
repair constant. Singer scale check (evidence, not input):
$d_N\approx0.167$–$0.258$ boxcar, vs whole saturation budget
$1-2\sqrt2/3\approx0.057$ — payments of the required order exist in
nature; Singer is not profile-tight, so this does not evidence (H3)
directly.

### 4.2 Parity — everything is reflection-even; no sign is borrowed

Under reflection $\mathcal R$: $\delta\mapsto-\delta$,
$\omega\mapsto-\omega$ (with sides swapped), so
$C_q(\delta,\omega)$, $e_q$, $\Delta a$, $\Delta b$, $G$, $\tau$ are
invariant; $d_N^{(\bar K)}$ and $\mathrm{Loss}_N$ are invariant
($\bar K$ symmetric, $e$ same at both ends). The bridge therefore
never needs an odd ownership statistic (e.g. left-minus-right owner
split $S_N$), and — the contrapositive check — no mirror-choice
trick can flip the sign of $e$: flipping $\omega$ alone changes the
parent's $L_q,R_q$, not $(\bar p,\bar w)$, so $e$ is unchanged.
**Sign forcing:** if $\sum_r\lambda_rC_q(\delta^{(r)},\omega^{(r)})
\le0$ for all $q$, then $e\equiv0$ and $(\bar p,\bar w)$ is feasible
symmetric with $\bar\gamma=\gamma_{\mathcal P}-G$. Hence any parent
whose symmetrization is infeasible has cross term **positive** at
some active $q$ — the deficit sign is forced, and the payment sign
in (H1) ($-d_N$, $d_N\ge0$) is the only sign that can offset it.
Cross-term sign vs deficit sign: consistent, no free lunch, no
sign error available.

### 4.3 Convexity — escaping both symmetrization subcases

If $\delta\equiv0$ (symmetric kernel) or $\omega\equiv0$ (common
boundary), Phase 1B §5 gives $e\equiv0$: the relaxed certificate is
feasible, $L_0=0$, (H3) collapses to scalar ML
$\liminf d_N^{(\bar K)}\ge\delta_{\mathrm{dir}}$, and the bridge
conclusion is exactly ML-alone (conditional on the symmetric floor,
$G\le\tau$ then, so no combined advantage — as it must be).
Combined advantage requires **both** asymmetries present with
$e\not\equiv0$ on the profile support and $e$ non-constant there
(if $e$ is constant $e_0$ on the support,
$\mathrm{Loss}_N$ is determined by endpoint mass alone and (H3) is
again scalar ML in disguise). The design escapes the convexity
obstruction because feasibility is demanded of no single object:
the parent is feasible in model B, the average is feasible
*relative to $A$* after pricing, and (H3) is a non-convex joint
condition on $A$ (correlation between two functionals), which is
exactly the kind of input a convex feasible-set argument cannot
supply or refute. Fixed-$\gamma$ non-convexity (Phase 1B §3) is
what makes $G>0$ with $e>0$ possible at all.

### 4.4 Order-of-asymmetry check

$e_q\le\sqrt{\Delta a\Delta b/2}$ is second-order in asymmetry
amplitudes ($\|\delta\|,\|\omega\|$), while
$G\approx(b\Delta a+a\Delta b)/(2\gamma)$ is also second-order
($\Delta a,\Delta b$ are squared norms) — same order, so for small
asymmetry the competition is decided by constants:
$G$ vs $L_0\le\|e\|_\infty\cdot(\text{profile mass})$, with
$\|e\|_\infty\le\sqrt{\Delta a\Delta b/2}$ and
$G\ge\sqrt{\Delta a\Delta b}\cdot(\text{AM–GM factor }\to1
\text{ when }b\Delta a\approx a\Delta b)$.
So $G/\|e\|_\infty$ can approach $\sqrt2$ in the balanced regime,
and $L_0<G$ then hinges on profile mass where $e$ is near-maximal
being $<\sqrt2$ in $N^{1/4}$ units — plausible only if $e$ peaks
where renewal density is low (deep in the strip, $t$ large, or at
$t=0$ where the atom sits but block mass is thin). This is a
concrete shape condition on the parent, checkable from any
candidate certificate without new theory. It also shows the design
does not secretly prove too much: if $L_0<G-\tau$ held for a parent
sequence with $\tau\to0$, (H3) would be unnecessary
($\delta_{\mathrm{dir}}=0$ allowed in the algebra) and the floor
would fall to profile pricing alone — possible, but then the
burden shifts entirely to (H1)+(H2) and parent existence, and the
symmetric-floor intuition says $e$'s peak will not cooperate that
well. The design is honest about which term pays.

---

## 5. (d) Kill condition [EXACT]

Define, for a parent $\mathcal P$,
$\delta_{\mathrm{dir}}^*(\mathcal P):=
\inf\{\liminf_N[d_N^{(\bar K)}(A_N)+(L_0-\mathrm{Loss}_N(A_N,e))]:
(A_N)\text{ profile-tight}\}$ (the best constant (H3) could have).

> **Kill condition.** The combined route cannot beat the floor iff
> $$\sup_{\mathcal P\text{ feasible model-B}}
> \big[\,G_{\mathcal P}-\tau_{\mathcal P}-L_0(e_{\mathcal P})
> +\delta_{\mathrm{dir}}^*(\mathcal P)\,\big]\ \le\ 0,$$
> (sup over parent sequences with controlled $o(1)$ in (H1), limits
> understood). In particular each of the following sufficient
> kills, in decreasing strength:
>
> **(K1) Repair-sharp kill.** ML-REPAIR (Phase 2B §4.3) holds with
> sharp constant *and* profile loss pricing equals repair cost:
> $L_0(e)\ge G-\tau+\delta_{\mathrm{dir}}^*(\mathcal P)$ for every
> parent — i.e. the cross-term deficit, priced against the renewal
> profile, always costs at least the symmetrization gains plus
> whatever joint ownership payment exists. Then
> $\varepsilon\le0$ for every parent and the combination is dead
> even if scalar ML is true with small $\delta$ (ML-alone would
> still live; only the combination dies).
>
> **(K2) Decorrelation kill.** There exist profile-tight sequences
> with $d_N^{(\bar K)}\to0$ and
> $\mathrm{Loss}_N(A_N,e)\to L_0(e)$ simultaneously for every
> parent profile $e$ in the competing class — i.e.
> $\delta_{\mathrm{dir}}^*=0$ and endpoint concentration where $e$
> peaks is compatible with near-complete short-difference
> ownership. Then (H3) is false for every $\delta_{\mathrm{dir}}>0$
> and the bridge needs $G>\tau+L_0$ outright (asymmetric-alone
> strength).
>
> **(K3) Interface kill.** (H1) fails in sign or scale: the
> missing-difference slack for kernel $\bar K$ does not credit at
> coefficient scale against covering loss (e.g. the two terms live
> in different normalizations once indices are pinned), or
> $\mathrm{Loss}_N$ is unbounded on profile-tight sequences
> ($L_0=\infty$, $e\notin L^1(\varphi)$ forced). Then no pricing
> exists and the design collapses to its two parents separately.
>
> Note what does **not** kill it: an LP/QP failing to beat
> $2\sqrt2/3$ on a grid (excludes that grid only, per doctrine);
> scalar ML failing ($\liminf d_N=0$ on some profile sequence —
> (H3) can still hold via the $L_0-\mathrm{Loss}_N$ term); the
> symmetric floor (S) holding (it constrains $e\equiv0$ objects
> only). A verified rational parent with
> $G-\tau-L_0>-\delta_{\mathrm{dir}}$ for a proved
> $\delta_{\mathrm{dir}}$ wins outright, per the asymmetric
> evidence rule.

---

## 6. (e) Highest-leverage lemma

> **Lemma JCO (joint concentration–ownership) [TO-PROVE, the one
> lemma].** There exist a feasible model-B parent $\mathcal P$
> (or controlled parent sequence) with deficit profile
> $e\not\equiv0$ non-constant on the renewal support, and
> $\delta_{\mathrm{dir}}>\tau_{\mathcal P}+L_0(e)-G_{\mathcal P}$,
> such that for every profile-tight Sidon sequence $(A_N)$,
> $$\liminf_{N\to\infty}\Big[d_N^{(\bar K)}(A_N)
> +\big(L_0(e)-\mathrm{Loss}_N(A_N,e)\big)\Big]
> \ge\delta_{\mathrm{dir}}.$$
> In words: a profile-tight Sidon set cannot simultaneously
> (i) own almost all short differences at $\sqrt N$ scale and
> (ii) concentrate endpoint mass where the cross-term deficit $e$
> is maximal. At least $\delta_{\mathrm{dir}}$ of coefficient-scale
> payment is always present, in one channel or the other.

**Why this is strictly stronger than either route alone.**
Scalar ML is JCO with $e\equiv0$ (then $L_0=\mathrm{Loss}_N=0$):
JCO allows $d_N^{(\bar K)}\to0$ along a sequence provided
$\mathrm{Loss}_N\le L_0-\delta_{\mathrm{dir}}$ there, a conclusion
scalar ML forbids needing and cannot use — so JCO is a strictly
weaker hypothesis than ML whenever $e$ is non-constant on the
support (the correlation term has room to be positive).
Asymmetric-alone is JCO with $\delta_{\mathrm{dir}}=0$ and
$G>\tau+L_0$: JCO allows $G-\tau-L_0<0$, i.e. parents that lose
against profile pricing, provided ownership pays the difference —
strictly weaker than beating the floor by certificate alone.
And the conclusion $\varepsilon=\frac12\min\{\kappa_1,
G-\tau-L_0+\delta_{\mathrm{dir}}\}$ is strictly larger than either
route's $\varepsilon$ when both $G-\tau-L_0$ and
$\delta_{\mathrm{dir}}$ contribute positively. One lemma, both
pyramids, exact bridge: the cross-term profile $e$ is the shared
explanation — it is simultaneously the reason symmetrization fails
(Phase 1), the shape ML/OWN must pay against (this design), and
the quantity whose profile pricing decides the kill condition (§5).
Hypotheses crossed by JCO if proved: (H3) only. (H1), (H2), parent
existence remain separate debts, listed in §3 — JCO does not
absorb them.

**First test of JCO (cheap, no LP).** For any candidate parent the
asymmetric burner produces, report $(G,\tau,e(t))$ and compute
$L_0$ against the renewal density; the required
$\delta_{\mathrm{dir}}$ is then a number, and JCO becomes a
quantitative question about profile-tight sets at that number —
falsifiable in principle by a profile-tight construction with
$d_N\to0$ and endpoint mass tracking $e$'s peak (K2), which is
exactly the falsifier shape the D-term programme already knows how
to state.

---

## 7. Labels summary

- **Proved/exact here:** gain formula, $\varepsilon$ algebra from
  (H1)–(H3), parity and sign-forcing, subcase collapse, kill
  condition as stated. Lean: scalar interface only
  (`Interface.lean`), core Lean, zero sorry, standard axioms —
  labelled interface, not a proof of (H1)–(H3) or of any bound.
- **Assumed inputs:** (H2) quantitative $\kappa_1$, (H3)/JCO
  $\delta_{\mathrm{dir}}$, parent existence with controlled
  $(G,\tau,L_0)$.
- **To prove:** (H1) relaxed-certificate interface with re-pinned
  $d_N^{(\bar K)}$; $L_0(e)=\int e\varphi$ identification; JCO.
- **Not claimed:** any improvement of the Sidon constant, any
  parent below the floor, scalar ML, model-B lemma, symmetric
  floor. No LP run, no PR, no merge, no submission.
