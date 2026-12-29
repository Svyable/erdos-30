# Bilateral rank obstruction for wrapped endpoint sums

**Scope:** unconditional finite inequalities for actual integer Sidon sets,
plus a conditional transfer to coefficient 0.94. Not a new unconditional
upper-bound record, not the resolution of Erdős #30, and no priority claim.

## 1. Quarter-square obstruction, independent of width

Let L,R be finite sets of nonnegative integers, each Sidon, with
injective ordered cross sums. Write U=(L+R)\(Delta+(L) union Delta+(R)).
For |L|=|R|=m>=2:

    m^2 <= 4 |U| + m + 14.

No restriction on the diameter or ratio of scales is needed. Compare
concurrent PR #81 (within-color endpoint sums, rather than the cross
sums here): https://github.com/Svyable/erdos-30/pull/81 at b13e19f.
This is an independent complementary rank argument; the two slot
families need not be disjoint, so their bounds cannot be added blindly.

For a fixed left mark l and a realized sum l+r=y-x, the internal top
owner y>=l. If x,y are in L, injectivity of cross sums x+r gives at
most ONE choice of r per top y. If x,y are in R, Sidon uniqueness of
x+r gives at most TWO choices. Consequently the represented row
count is at most |{y in L:y>=l}|+2|{y in R:y>=l}|, and symmetrically.

Let H=tail(L,t), J=tail(R,t), h=|H|, j=|J|, i=|H intersect J|.
Count cells incident to either high family on the SAME grid.
There are m(h+j)-hj such cells, all with distinct cross-sum labels.
The row budgets sum to at most
    (h^2+h+j^2+j)/2 + 2(hj+i).
The diagonal correction follows from the exact opposing half-grid
identity; neither high-high cells nor equality ties are assumed disjoint.
Hence
    2m(h+j) <= 2|U|+(h+j)^2+4hj+(h+j)+4i.
Cross injectivity implies |L intersect R|<=1. Choose t so the union
tail has floor(m/2) marks. Then |m-2(h+j)|<=2,
2(h+j)<=m+2 and 4hj<=(h+j)^2. Completing the square gives the
displayed quarter-square bound, including the finite error 14.

This is an exact owner-value argument. The previous width-dependent
cumulative shell-count falsifier does not falsify it.

## 2. Actual integer interval and the renewal bridge

For actual disjoint ordered subsets X,Y of a Sidon set A, define
    L={x-a:x in X}, R={b-y:y in Y},
where a<=x and y<=b. The actual Sidon predicate implies both
individual Sidon hypotheses and cross injectivity. Each reflection
preserves positive internal differences. Assume balanced cardinality
m and each wrapped sum <= H.

Let F=|(Icc 1 H)\Delta+(A)| and E=|U intersect Delta+(A)|.
Every realized slot in E has an actual owner (x,y) in A, neither
both in X nor both in Y. This does NOT automatically mean both
owners lie in the middle. The possible zero slot is charged once:

    m^2 <= 4(F+E)+m+18.

For N>=10^7 let q=N^(1/4), M=floor(sqrt(2)*N^(3/4)), H=M/2
with natural division. The existing exact renewal certificate in
research/renewal-deficit-port says a counterexample to
    |A| <= sqrt(N)+0.94*N^(1/4)+3
has F<q^2/100. The new verified bridge proves
    m^2 < 4E+q^2/25+m+18.
Conversely the weak reverse inequality suffices for the 0.94 bound.
The missing-set identification is exact, not an informal comparison
between two definitions or between two different Sidon sets.

If the two endpoint atoms supply m=(1/sqrt(2)+o(1))*q marks
and their wrapped sums lie in [0,H], the displayed bill would force
    E >= (23/200-o(1))*sqrt(N)
on any sequence beating 0.94+3. That profile extraction is still
owed; these are conditional asymptotics, not a new universal bound.

## 3. Verification and boundary

Rank.lean: all 32 named declarations strict local exit 0 on the
repository's pinned v4.35.0-rc2, standard axioms only.
All 32 also recompiled on v4.36.0 in the isolated pinned Umaru donor
with the donor's identical IsSidon definition; RenewalBridge.lean
adds 4 audited declarations, strict local exit 0.
The prior head 7f2421dd15b9931d2b2aeb6506381982f1da3348
has all seven GitHub workflow runs green, including the renewal port
(run 49146272324). New literal-head CI is a separate gate.

Exact Python normal and optimized replay: 541 instances, 2309 row
checks, 96 actual external-owner checks. Includes all genuine Sidon
subsets of a 14-site interval with balanced extreme clusters, geometric
rulers up to m=40, a compatible unequal pair, and a non-Sidon /
noninjective counterexample to dropping the hypotheses. The geometric
replay uses a sparse missing-count formula, not an enormous allocated
interval. Finite checks do not imply asymptotic uniformity.

## 4. Remaining flip

The gap has been narrowed to a concrete external-owner cost on the
same actual set. Prove uniform endpoint-profile extraction and bound
these realized wrapped slots below the stated threshold, or charge
their incidence to the exact Gram slack. In particular, do not assume
external owners cannot be supplied by middle marks. The latter is the
central unsolved combinatorial estimate.

No upstream, Palomar, or merge action.
