# Defect-tolerant, localized Sidon construction

**Status:** 15 NEW strict local Lean declarations (v4.35.0-rc2,
warningAsError=true, exit 0, standard axioms only). Canonical Erdos30.h,
not a surrogate extremal function. Exact-head CI is a separate gate.
No resolution of Erdős #30 or unbounded surplus, no historical
priority claim, and no Palomar/upstream action.

## 1. Stop requiring an exact perfect difference set

For finite integer marks A, let P={(x,y) in A² : x<y}, and choose
a label color(d) for positive lag d=y-x. Ordinary lag is the identity;
for cyclic representatives 1..M one can use min(d,M-d).

Define d(A)=|P|-|image color(P)|. Choose one representative edge
for every label. Delete the first endpoint of every nonrepresentative
edge. Every remaining edge is representative, so its label is unique.
Because ordinary equal positive differences have equal labels, the
result is an actual Sidon set (including repeated summands).
The number of removed vertices is at most d(A).

For arbitrary forbidden set W, if A\W is contained in [1,N],
the stronger LOCALIZED estimate is

    |A| <= h(N) + |A intersect W| + d(A\W).

Indeed first discard W and only THEN apply representative repair.
This avoids paying for collisions incident to discarded marks. This
finite theorem is implemented in repair_bound_h_after_trim. It
applies to arbitrary A, including non-perfect cyclic seeds.

## 2. Exact energy credit (certified label-histogram version)

For each label j let m_j count its unordered edges. In the Lean module,

    d(A) = sum_{realized j} (m_j-1),
    D(A) = 2 sum_j m_j (m_j-1),
    4 d(A) <= D(A).

The inequality follows termwise, as m_j is a positive integer.
For actual binary cyclic representatives modulo odd M,
color(d)=min(d,M-d), let k=|A| and c(u) be the ordered modular
difference count. Each unordered edge contributes once at j and once
at M-j, so c(j)=c(M-j)=m_j, c(0)=k, and sum m_j=k(k-1)/2.
Therefore the exact cyclic correlation-energy identity is

    sum_u c(u)^2 - (2k²-k) = D(A).

This last identification with cyclic correlations is WRITTEN and
independently replayed, not yet a Lean bridge to EnergyGate.correlation.
The Lean statements use the actual finite label histogram; no
unproved covariance hypothesis is used by their proofs.

## 3. Sharp margin certificate

Let b=|A intersect W|+floor(D(A\W)/4). If A\W lies in [1,N],
then h(N)>=|A|-b. For every integer C>=0 with C+b<=|A|,

    N <= (|A|-C-b)^2
       ==> h(N)-sqrt(N) >= C.

This is local_energy_margin_exact, proved in Lean. The linear sufficient
version (trim_local_energy_credit) sets k=q+1, M=q²+q+1, N=M-L,
W=(N,M] and uses q+L >= 2k(C+b). The *sharp* inequality equivalently
retains the extra credit (C+b)^2:

    q+L + (C+b)^2 >= 2k(C+b).

This genuinely weakens the previous requirement of an exact PDS with
a completely empty window. But it is a sufficient criterion, not
an existence theorem: constructing a sequence with C unbounded is
still open. In particular arbitrary near-Sidon seeds are not assumed
to exist, and the full two-sided subpolynomial-error conjecture is
strictly different.

## 4. Finite exploration and exact replay

We independently exhaustively scanned the unit dilates of Singer seeds
for q=7,11,17,23,31,43,59,71,101,127,149,199,251,307, considering cuts
with 0..6 deleted consecutive marks (bounded by q-1).
The exact replay ships witnesses, not all the enumeration code.
No record/priority claim is made.

| q | removed | unpunctured N | punctured N | retained card |
|---:|---:|---:|---:|---:|
| 23 | 1 | 426 | 373 | 23 |
| 43 | 2 | 1597 | 1431 | 42 |
| 71 | 1 | 4479 | 4331 | 71 |
| 101 | 1 | 9219 | 8898 | 101 |
| 127 | 2 | 14960 | 14349 | 126 |
| 199 | 1 | 37357 | 36817 | 199 |
| 251 | 1 | 60062 | 59050 | 251 |

For q=199, multiplier 6856 modulo 39801 and the cyclic arc starting
at sorted gap index 19 (0-based) remove one interior mark. The retained
199 marks in [1,36817] have all unordered sums unique. Since
192²=36864>36817, h(36817)-sqrt(36817)>7. The unpunctured optimum
of the same chosen affine Singer orbit is independently replayed
by --full-scan: 200 marks in [1,37357], with surplus below 7.
The comparison is exact using
s=N0-N-r²>0 and s²>4r²N. At q=251 the punctured witness similarly
gives surplus >7 (approximately 7.998, NOT >=8).

As a non-perfect seed control, replace the one discarded q=199
mark by 36818 inside the forbidden suffix. Global energy surplus
792, retained energy surplus zero. Localized credit remains valid.
This is an intentionally constructed positive control for localization,
not a new extremal construction independent of Singer.

Both normal and optimized Python pass:
* 10,240 repair/window/color cases (6,367 strict local improvements).
* 21,102 exhaustive cyclic correlation/energy identities for
  k=2,3,4,5, M=k²-k+1, including non-perfect binary sets.
* Seven punctured witnesses and the non-perfect seed control.
* Normal mode --full-scan also independently recomputes the best
  unpunctured q=199 cut. No assertions are used for checker acceptance.

## 5. Verification and provenance

Run from root:

    lake exe cache get
    lake build Erdos30
    lake env lean -DwarningAsError=true research/singer-defect-repair/Repair.lean
    python3 research/singer-defect-repair/check_repair.py --full-scan
    python3 -O research/singer-defect-repair/check_repair.py

All 15 named audits passed locally; no proof escapes. Prior draft
ShortInverse.lean (11 named declarations), EnergyGate.lean (6),
and FiniteBonferroni.lean (2) were repaired and each passed strict local
checking too. Exact-head workflow independently checks new sources.

The positive-difference characterization and representative deletion
argument are elementary combinatorial tools, not claims of discovery.
For context: Ruzsa's 2026 survey, DOI 10.1112/jlms.70702, discusses
modular constructions and large-gap cuts; MathOverflow question
265085 discusses the unbounded relative-gap problem. Earlier
Fugsukjit (2026-11) dilated Singer moment route is credited in the
parent PR. Novelty of the localized formulation is not established.
The mathematically decisive missing input is a family with unbounded
margin under the sharp local repair budget, not another formal
relabeling of that input.
