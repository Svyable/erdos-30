# The reflected wedge ledger for Sidon sets

This is a supporting reduction for the middle-fill attack on Erdős #30. It does not improve the upper bound for arbitrary Sidon sets. No priority claim.

## Exact bridge: one gap, one pair of owners

Let \(B\) be the middle of an integer Sidon set \(A\), and let \(S\) be any set of allowed sum slots. Join distinct \(x,u\in B\) when \(x+u\in S\). If two edges \(xu,xv\) share \(x\) and \(u<v\), set \(s=x+u\) and \(d=v-u\). The two slot labels are \(s,s+d\). Conversely, a wedge starting with \(s\) at displacement \(d\) uses the unique middle pair \((u,u+d)\) with positive difference \(d\), if it exists. Only the common vertex \(x=s-u\) is free.

Thus the exact starting-slot set is
\[
 W_d=(S\cap(S-d))\cap\bigl[u+(B\setminus\{u,u+d\})\bigr].
\]
If an endpoint pair (or an endpoint–middle pair) owns \(d\), then \(W_d=\varnothing\). In particular \(W_d\) is itself a Sidon set, not an arbitrary subset of the overlapping sum slots.

Let \(\mathsf{sid}(X)\) be the maximum Sidon subset size of finite \(X\). Let \(E\) be the number of graph edges. Then
\[
 2E-|B| \ \le\ \sum_{x\in B}\binom{\deg(x)}2\
 =\ \sum_{d>0}|W_d|\
 \le\ \sum_{d\in\Delta^+(B)}\mathsf{sid}\bigl(S\cap(S-d)\bigr).
\]
The first inequality is \(\binom{k}{2}\ge k-1\) pointwise. The equality counts each wedge once; positive difference uniqueness makes \((s,d)\) identify at most one wedge. This couples overlapping slots on two cuts to the actual short-difference inventory. Replacing \(\mathsf{sid}\) by a raw slot count is a relaxation. For instance, if all positive differences between slots in \(S\) are endpoint-owned, the graph is a matching even if the raw slot count would admit more edges than \(\lfloor |B|/2\rfloor\).

## Quantitative consequence in the minimum-width saturation model

Write \(m=\sqrt N\). Assume \(|B|/m\to1\) and the pinned minimum-width saturation model's window variance law: for \(h=\lfloor tm\rfloor\) with \(t\ge1\) fixed, \(\sum_c(X_c-\bar X)^2=(1/3+o(1))m^2\). Here \(X_c=|B\cap[c,c+h-1]|\), with windows extended by zeros so reflection about \(M=N+1\) permutes them. The standard variance transfer uses endpoint-internal difference density \((1-s)_+\) and negligible additional holes and cross-differences on the microscopic scale; the variance law is an explicit hypothesis here, not an assertion for every near-extremal set.

If the window reflection is \(J(c)=M+1-h-c\), then
\[
 \sum_c X_c X_{J(c)}
 =\sum_{x,y\in B}(h-|x+y-M|)_+
 \ge (t^2-1/3-o(1))m^2 .
\]
The inequality is the variance bound applied to the reflected covariance, or follows by expanding the square of \(X_c+X_{J(c)}-2\bar X\). A represented sum has at most two ordered representations. The \(K\) distinct represented sums in \(|s-M|<h\) have total triangular weight at most \(Kh-\lfloor K^2/4\rfloor\), by choosing the \(K\) nearest integer offsets to zero. Writing \(\kappa=K/m\) therefore gives \(\kappa\ge 2t-\sqrt{2t^2+2/3}-o(1)\). Diagonal sums account for only \(O(\sqrt m)\) of these slots: their marks lie in an interval of length \(O(m)\), and their distinct positive differences obey the ordinary difference-count bound. Thus \(E\ge K-o(m)\).

At \(t=3/2\), the identity forces at least
\[
 \bigl(5-2\sqrt{31/6}-o(1)\bigr)m
\]
shared-vertex wedges, about \(0.454m\), using differences at most \(3m\). An averaged slot-count argument cannot see this requirement. The open step is a competing upper bound on this wedge ledger with the actual endpoint mask removed. No contradiction, nor a uniform result beyond the pinned model, is asserted.

## Checks

The adjacent Lean module proves the three exact structural assertions: translated ownership, exclusion of endpoint-owned gaps, and the Sidon property of the translated wedge starts. The degree sum and limiting consequence above are written proofs. Run the local Lean checker on the module and the JavaScript replay on the exact finite ledger. The replay enumerates 67,959 tested configurations with 14,223 wedges, 593,091 displacement-owner checks, and 205,524 endpoint-owned exclusions.

Reproduce from the repository root:

```sh
lean -DwarningAsError=true research/reflected-wedge/ReflectedWedge.lean
node research/reflected-wedge/replay.mjs
```

Verified with Lean v4.35.0-rc2. The three declarations report only `propext` and `Quot.sound`.

## Cross-scale rectangle coupling (2026-12-10)

Claimed scope: extend the reflected-wedge ledger, based on
`0e55ca79bccda15a8c33be3862d42df6208b5df9`, rather than duplicate the
endpoint-ownership burners. The missing target is a uniform upper bound on
the wedge ledger after imposing the actual endpoint-owned difference mask,
strong enough to contradict the saturation demand. Neither that bound nor
the transfer to the unrestricted asymptotic target is established.

**Lean-checked supporting results.** If two starts `s, s+e` belong to
`W_d` with `e>0`, then `d≠e` and `s,s+d` belong to `W_e`.
Moreover for fixed `(d,e)` there is at most one such starting slot.
The proof fixes the owners of each positive difference using Sidon
uniqueness; the two pairs of owners are disjoint.

Consequently, as a written combinatorial corollary, make a simple
undirected graph whose vertices are positive middle differences, with
edge d--e when the two ledgers support a rectangle. The degree at d is
exactly choose(|W_d|,2): every pair of starts at d determines e, uniqueness
makes that map injective, and the transpose makes adjacency symmetric.
For S contained in [L,U], every edge additionally satisfies d+e ≤ U−L.
The pair of owners of e is disjoint from that of d. In particular
endpoint-owned differences cannot be vertices. This is a coupled
capacity constraint, not an independent per-scale slot count.

Next exact obligation: formalize the graph degree identity and derive
a competing upper bound with the actual endpoint mask, rather than a
free abstract graph. The rectangle theorems alone do not prove a
positive uniform defect or a new asymptotic coefficient.

Verification on the pinned Lean v4.35.0-rc2, using only Lean core:

    lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true research/reflected-wedge/ReflectedWedge.lean
    python3 research/reflected-wedge/replay_rectangles.py

Lean exit 0; both new declarations and the three existing ones report
only `propext, Quot.sound`. Finite stress test: 5436 configurations,
24358 wedges, 11160 directed rectangle checks. No independent kernel
replay or full project build is claimed. No Palomar submission.

## Rectangle-only obstruction and interval geometry (2026-12-10)

Six further supporting declarations, checked with the pinned core Lean
v4.35.0-rc2 and warning-as-error: `edge_iff_unique_start`, `edge_symm`,
`edge_irrefl`, `edge_masked_capacity`, `interval_aligned_edges`,
`interval_wedge_split`. Each has only propext and Quot.sound in its
axiom audit. The first is the pointwise bijection underlying the degree
identity, not a formal finite-cardinality theorem. The fourth includes
the actual ambient Sidon endpoint mask; the last two use interval
geometry (without an asymptotic assumption).

**Negative result (written proof, finite replay, not Lean-certified):**
a rectangle-only capacity obstruction cannot be deduced from Sidon
uniqueness and a linear-width interval of sum slots alone. For every
positive integer n, let a_i=32n*5^i, d_i=3n+i, e_i=5n+i, c_i=i for
0<=i<n. Take the four marks

    -a_i, -a_i+d_i, a_i+c_i, a_i+c_i+e_i

in each block, with S=[0,7n]. All unordered sums including diagonal sums
are distinct: their coefficient vectors on the powers of 5 have
entries in [-2,2]. Distinct vectors give integer base-5 values differing
by at least one (the leading nonzero difference dominates all lower
digits, whose absolute values are at most four). The offsets of every
sum are in [0,14n), so multiplication by 32n separates different
vectors. Within a nonzero vector, either a repeated sign/index gives
the three distinct offsets 0,d_i,2d_i or the corresponding e_i
increments (with a fixed shift), or two distinct signed indices give
four distinct offsets, because their increments are positive and
distinct across all signed indices. A zero vector consists of the
two opposite signs in a single block, yielding offsets c_i, c_i+d_i,
c_i+e_i, c_i+d_i+e_i. These four families occupy disjoint intervals
[0,n), [3n,5n), [5n,7n), [8n,11n); each is injective in i.

Only the first three zero-vector sums per block lie in S. Thus the
sum graph is n disjoint four-vertex paths, with 3n edges, 2n wedges,
and exactly one wedge at each distinct displacement d_i and e_i.
There are no rectangles. With m=4n, the wedge load is m/2, exceeding
the conditional minimum-width model's ~0.454m demand, and S has width
7m/4 (<3m). Translation makes all marks nonnegative and shifts S,
preserving every assertion. **The diameter grows exponentially**, so
this is NOT a counterexample to the dense saturation model or to
Erdős #30; nor does it realize that model's endpoint profile. It
isolates the missing density/ownership bridge.

Finite replay (independent of Lean): `python3 research/reflected-wedge/replay_singletons.py`
checks n=1..32, 1584 edges and 1056 wedges in aggregate. These finite
checks are not a substitute for the written unrestricted construction.

**Re-ranked frontier.** A bound on rectangles, even with the residual
width constraint, leaves singleton wedge mass uncontrolled. The next
target is a quantitative joint bound on singleton wedge mass and
multiple-wedge mass under the actual dense near-saturation hypotheses:
diameter O(m^2), endpoint short-difference profile, and multiscale
window/energy constraints. In the minimum-width model it must yield
total wedge mass strictly below (5-2sqrt(31/6))m asymptotically.
The new interval splitting and aligned-edge lemmas are possible
interfaces; no such uniform bound has been proved. The full finite
degree identity can be formalized later if this stronger route needs
it. No independent kernel replay or full project build performed.

## Singleton fringe / overlap coupling (candidate, Dec 10)
Isolated continuation from 75c4148. Claim: singleton/multiple wedge
coupling in actual interval sum graphs, not the full asymptotic theorem.
For x<y and singleton leaf pairs (u,v),(a,b), assuming neither center
is a leaf of the other's pair, uniqueness implies x+a<L and y+v>U:
otherwise the other center would also own the pair. Thus a<u and b<v.
When u<b, interval convexity gives the four sums x+u,x+b,y+u,y+b
in the window, producing RectEdge (b-u) (y-x). The transpose makes
y-x a multiple-wedge displacement.

Written counting corollary (not Lean formalized): choose one singleton
pair per center, r centers. At most 2r unordered center pairs are
diagonal exceptions (each chosen pair names only two leaves). For
every other positive-overlap pair, charge y-x to a multiple-wedge
displacement. The Sidon property makes this charge injective over
distinct center pairs. Hence #positive overlaps among representatives
is <= M+2r, with M the number of multiple-wedge displacements, and
all nonexceptional endpoint coordinates are strictly antitone.
In particular, the overlap graph has an independent set of size
at least r^2/(5r+2M) for r>0 (standard greedy/random-order bound).
This is a coupling, not yet a coercive inequality at the pinned
coefficient. Selecting one pair per center can lose singleton mass;
touching intervals also need separate treatment. Next obligation:
quantify concentration of multiple singleton pairs per center and
use the actual endpoint mask and near-extremal gap distribution to
turn the coupling into a uniform normalized defect.

Three candidate Lean declarations appended: singleton_center_antitone,
singleton_overlap_rectangle, singleton_center_of_unique_start.
Replay with pinned core Lean 4.35.0-rc2 and warning-as-error:
  lean +leanprover/lean4:v4.35.0-rc2 -DwarningAsError=true research/reflected-wedge/ReflectedWedge.lean
The check was launched but not completed at checkpoint, under severe
machine swap pressure; no new Lean certification or axiom-audit result
is claimed. Independently run Python replay:
  python3 research/reflected-wedge/replay_singleton_fringe.py
Initial local enumeration: 384 Sidon sets, 65664 windows, 33724
singleton occurrences, 12670 representative pairs, 12642 diagonal
exceptions, 0 positive nonexceptional overlaps. A separate explicit
six-mark fixture supplies the nonvacuous positive-overlap case:
B={0,1,20,22,25,29}, window [21,29], unique centers 0 and 1 for
leaf pairs (22,29) and (20,25), respectively; the intersection
(22,25) is owned twice, and (0,1) has centers 22 and 25.
No D-gap, uniform epsilon, or full solution claimed.

## All-pair fringe localization
Four additional candidate declarations: singleton_fringe_bounds,
singleton_of_fringe_bounds, singleton_fringe_slack, ordered_fringe_coordinates.
For actual predecessor p and successor q of x, if neither is a leaf,
ordinary singleton pairs are exactly the pairs of distinct noncenter marks
u<v in the two fringes [L-x,L-p) and (U-q,U-x]. The converse uses the
no-intermediate-mark assumption. Thus for integer coordinates their
displacement d has slack 0 <= (U-L)-d <= q-p-2.
For consecutive centers the two families of fringes are separately
disjoint. All ordinary singleton differences across centers are globally
distinct by Sidon uniqueness (the same leaf pair cannot have two singleton
centers). In particular, among centers with q-p <= H (integer H>=2),
there are at most H-1 ordinary singleton wedges in total, because their
differences occupy a common band of H-1 integer slots. This last
cardinality corollary is written, not Lean formalized.
At fixed H this is a genuine all-pair capacity rather than one
representative per center. Large-gap and diagonal-exception populations,
and the quantitative near-extremal profile transfer, remain open.
Independent exhaustive enumeration on 384 Sidon sets / 65,664 windows
checked 52 nonexceptional interior-center singleton occurrences.
The seven candidate declarations are included in the isolated CI audit.

## Finite common-band capacity with mask
FringeCapacity.lean adds three candidate finite declarations:
singleton_slack_injective, bounded_fringe_masked_capacity,
bounded_fringe_capacity. The map from all singleton triples (x,u,v)
to (U-L)-(v-u) is injective by positive difference ownership and
singleton uniqueness. The bounded-fringe family embeds in the
integer interval [0,H-2], with any justified forbidden slots removed.
This supplies a direct Finset cardinal inequality, not a claim that
a particular asymptotic endpoint mask has already been justified.
CI compiles the core module and the Mathlib interval counting adapter,
then audits all ten new declarations. Verification pending at commit.

## Eliminate interior diagonal exceptions with six-neighbor span
Choose three distinct marks on each side of the singleton center.
At most two are its leaves, so a nonleaf neighbor exists on each side.
The slack bound now uses the outer span and applies to every singleton
center with three neighbors on either side, regardless of diagonal
coincidences. The at-most-six boundary centers and centers with large
six-neighbor span still require control. All such bounded-span singleton
triples, without representative loss, satisfy the same masked capacity.
Also added the actual endpoint-owned mask bridge: if a slack slot has a
positive-difference owner with at least one endpoint outside B but
inside ambient Sidon A, no singleton middle triple can occupy that slot.
Five additional candidate declarations are included in CI. The seven
core declarations at fff50bf were independently verified in run
48704219658 with clean axiom output and the exact finite replay.
The subsequent cardinality and six-neighbor declarations remain pending
at this checkpoint. No asymptotic D-gap or improved coefficient claimed.

## Acceptance record

All 15 singleton-fringe declarations and 11 prerequisite reflected-wedge
lemmas were checked at `193ab9fd7ffe1c013b334ed519ce9b54b9cb0bab`
with the pinned Lean v4.35.0-rc2 and warning-as-error. The GitHub Actions
[run 48704781840](https://github.com/Svyable/erdos-30/actions/runs/48704781840)
passed, with all printed axioms contained in `propext`, `Quot.sound`,
and `Classical.choice`; the exact finite replay passed. This supersedes
all pending certification notes above for those declarations only.
The common-band and endpoint-mask cardinality bounds are certified
supporting lemmas. The representative-overlap graph counting corollary,
large-span/boundary mass bounds, asymptotic D-gap and inverse completeness
are not certified here. No improved coefficient, solution, or Palomar
submission is claimed. The PR acceptance gate checks the same Lean
files, full dependency axiom list, and finite replays on the proposed
merge; the main project verification remains unchanged.

## Joint singleton/rectangle capacity (bounded follow-up to #12)

Scope claimed: one common finite slack band, rather than a new profile
or asymptotic theorem. With S=[L,U], let T be bounded-fringe singleton
triples and F justified actual endpoint-owned slack slots. Let R be a
finite collection of rectangle-bearing slack slots in [0,H-2] minus F.
Singleton uniqueness rules out a rectangle at the same leaf difference;
Sidon uniqueness makes the singleton slack map injective. Therefore

    |T| + |R| <= |[0,H-2] minus F|.

This counts rectangle-bearing displacements, not rectangles with
multiplicity. The bridge uses the actual middle subset and ambient Sidon
property. For finite replay the nonvacuous fixture A=(0,1,3,8,12,18),
B=A without 18, window [2,11], H=11 has two bounded singleton triples,
two rectangle slots, one endpoint-forbidden slot and nine remaining
slots. The expanded replay also tests actual endpoint masks on small
Sidon sets. Acceptance: existing pinned warning-as-error compilation,
full 28-declaration axiom audit, expanded replay, and normal PR CI.
No certification asserted until these checks pass. No D-gap, boundary
mass estimate, uniform epsilon, or improvement of #30 claimed.
