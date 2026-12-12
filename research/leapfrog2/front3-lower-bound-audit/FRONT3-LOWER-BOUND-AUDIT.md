# Front 3 — Lower-bound coefficient audit, Erdős #30 (Sidon)
Date: 2026-12-10. Read-only research; no PR (audit default).

## Verdict (verbatim interval)

Pin the quantity first. Let F(N) = max |A|, A ⊆ {1,…,N} Sidon, and

  C* := limsup_{N→∞} (F(N) − √N) / N^{1/4}.

This is Tao's C_{5a} ("smallest constant such that Sidon sets in {1,…,N}
have cardinality N^{1/2} + (C_{5a}+o(1))N^{1/4}"). Constructions give
lower bounds on C* only through a subsequence N_j → ∞ (infinitely often);
an all-N lower bound is a different, liminf, quantity (see §4).

Known interval, verified live 2026-12-10:

  **0 ≤ C* ≤ 2√2/3 = 0.942809041582…**

- Lower end 0: Tao catalog 5a, "Known lower bounds" table has the single
  row `0 | [Si38]` (Singer 1938), and the page explicitly warns the
  2√2/3 smoothing barrier "does not bound C_{5a} from below — a different
  argument could go under it. The lower bound recorded on this page
  remains 0 [Si38]."
  https://teorth.github.io/optimizationproblems/constants/5a.html
- Upper end 2√2/3: [Uma26] row on same page — explicit
  F(N) ≤ N^{1/2} + (2√2/3)N^{1/4} + 4/9 for N ≥ 10^7, Lean-verified,
  Palomar PALOMAR-2026-12-05-000029 v1 (5 Dec 2026). (Catalog also lists
  Hou–Zhao 0.9435 [HZ26, arXiv:2607.01169] and unrefereed certificates
  down to 0.942809048611* approaching the barrier from above.)
- erdosproblems.com/30 (opened live via the catalog's link; page itself
  still lists CHO25 0.98183 as "current record", i.e. stale relative to
  HZ26/Uma26): h(N) = N^{1/2} + O_ε(N^ε)?, $1000, Singer [Si38] gives
  h(N) ≥ (1−o(1))N^{1/2} for all N. https://www.erdosproblems.com/30

**ε-window width = 2√2/3 − 0 = 0.9428090416… — the whole coefficient.
The window is maximally wide, not thin.** No positive c_low is known;
indeed not even F(N) ≥ √N + ω(1) infinitely often is known (Green's
Problem 31 asks to improve N^{1/2}+O(1) ≤ F(N), at least infinitely
often — still open). A fortiori F(N) > √N + cN^{1/4} i.o. is unknown
for every c > 0.

## 1. Per-construction table (guaranteed parameters)

Convention: N = number of integers in the interval. {1,…,N} and
{0,…,N−1} give identical F(N). A cyclic Sidon set in Z_M lifts to an
interval of N = M points (representatives), diameter ≤ M−1; integer
differences equal ⇒ congruent mod M ⇒ same ordered pair, so the lift
is Sidon. Replacing √N by √(N−1) or √(diam) shifts excess by
O(N^{−1/2}) — invisible at N^{1/4} scale. The O(1) excess differences
below come from k vs q and from gap-rotation, not from √ conventions.

| Construction | Parameters (guaranteed) | Excess k − √N | Ratio /N^{1/4} |
|---|---|---|---|
| Singer 1938, q prime power, perfect difference set in Z_{q²+q+1} | k=q+1, N=q²+q+1 | → 1/2 | → 0⁺ (guaranteed ≥ ~1/(2√q)) |
| Singer + gap rotation (below) | k=q+1, N ≤ q²+1 | ≥ 1−o(1) | guaranteed →0 lower bound; actual depends on max gap, unproved larger |
| Bose 1942 / Bose–Chowla, q prime power, in Z_{q²−1} | k=q, N=q²−1 | = 1/(2q)+O(q⁻³) → 0⁺ | → 0⁺ |
| Ruzsa 1993 (= Spence, q=p prime, CRT Z_{p−1}×Z_p ≅ Z_{p(p−1)}) | k=p−1, N=p²−p | → −1/2 | → 0⁻ |
| Hughes 1955 / Cilleruelo, group (F_q^×)² | k=q−2, \|G\|=(q−1)² | group excess −1 | 0 (group only; no cyclic/interval lift at these parameters) |
| Erdős–Turán 1941 parabola, integer form {2pa + (a² mod p)} | k=p, N=2p²−p | ~(1−√2)p → −∞ | → −∞; leading coeff 1/√2 only |
| Lindström 1969 | not a construction — upper-bound proof, coeff 1 (Cilleruelo: +1/2 additive) | — | — |

Derivations:
- Singer raw: √(q²+q+1) = q + 1/2 + 3/(8q) + O(q⁻²) [since
  (q+1/2)² = q²+q+1/4], so excess = (q+1) − √(…) = 1/2 − 3/(8q) + … → 1/2.
  Ratio ~ (1/2)/q^{1/2} → 0. This is the entire content of Tao's lower
  bound 0: C* ≥ 0, with excess Θ(1), not Θ(N^{1/4}).
- Singer gap rotation: the q+1 cyclic gaps sum to q²+q+1, average
  q + 1/(q+1), so max gap ≥ q+1 (integer > q). Rotate it to the end:
  diam ≤ (q²+q+1) − (q+1) = q², N = diam+1 ≤ q²+1,
  excess ≥ q+1 − √(q²+1) = 1 − 1/(2q) + … → ≥1. Still O(1).
  To get excess cN^{1/4} ≈ c√q this way needs a cyclic gap
  G ≈ 2c q^{3/2} (excess ≈ 1/2 + G/(2q)); average gap is ~q and no
  such gap is known for Singer sets. Dilate-gap results (Shakan 2020:
  some dilate of an n-set in F_p has gap ≥ 2p/n − 2, i.e. ~2√p at
  n~√p) are at the wrong scale by √q and, per Green #32 discussion,
  would not by themselves improve Green #31.
- Bose: √(q²−1) = q − 1/(2q) − …, excess → 0⁺. Bose–Chowla is the
  B_h generalization; Chowla's transfer is what turns Singer/Bose
  subsequences into (1−o(1))√N for all N.
- Ruzsa/Spence: √(p²−p) = p − 1/2 − 1/(8p) − …, excess → −1/2.
- ET parabola: group parameters |G|=q², k=q (excess 0 in F_q²), but
  the integer lift costs a factor 2 in N — historically the
  (1/√2 − o(1))√N lower bound (Hou–Zhao intro), superseded by Singer.

Classification check (2023): Eberhard–Manners, "The apparent structure
of dense Sidon sets", Electron. J. Combin. 30(1) (2023) #P1.33 —
"the best-known examples of dense Sidon sets" are exactly the five
above (ET, Singer, Bose, Spence/Ruzsa, Hughes/Cilleruelo), all from
projective planes; "all known dense Sidon subsets of abelian groups
come from projective planes." No 2020s interval construction improves
the second term. Forey–Fresán–Kowalski (2023, arXiv:2301.12878) give
new Sidon sets in abelian groups via generalized Jacobians, size
~√|A| — group examples, no interval coefficient gain. Post-2020
progress on #30 is entirely upper-bound side (BFR21 0.998, O'Bryant
0.99703, CHO25 0.98183, HZ26 0.9435, COT26 0.94304, Uma26 2√2/3).

## 2. Sign / order of the second term — what is actually known

- Infinitely often positive O(1): F(N) ≥ √N + 1/2 − o(1) (Singer raw),
  ≥ √N + 1 − o(1) (gap-rotated), along N = q²+q+1 resp. N ≤ q²+1.
- Growing excess i.o.: OPEN. Green #31: improve
  N^{1/2}+O(1) ≤ F(N) ≤ N^{1/2}+N^{1/4}+O(1) at least i.o. — neither
  side's improvement was known at list time; upper side has since
  moved (coefficient), lower side has not moved at all since 1938
  in second-term terms.
- Erdős conjecture (#30): h(N) = √N + O_ε(N^ε) for every ε>0; "may
  even be true that h(N) = √N + O(1), but Erdős remarks this is
  perhaps too optimistic" (erdosproblems.com/30). If true with any
  ε < 1/4, then C* = 0 exactly (upper o(N^{1/4}) + Singer Θ(1)
  excess i.o.). So the conjectured truth sits at the bottom of the
  interval, maximally far from the 2√2/3 ceiling: the ceiling is a
  method barrier (smoothing/Wiener–Hopf), with no evidence it is
  near the truth.

## 3. Diameter form (equivalent pin)

b_∞ := limsup_k (k² − diam_min(k))/k^{3/2} = 2C* (CHO25/COT26
normalization). Known: 0 ≤ b_∞ ≤ 4√2/3 ≈ 1.8856. Singer:
diam ≤ q² = (k−1)² = k² − 2k + 1, so b_k ≥ (2k−1)/k^{3/2} → 0⁺ along
k = q+1. COT26 (arXiv:2610.36207) figure caption, verified in search
extract: "it is possible that lim inf_k b_k = −∞ and lim sup_k b_k = 0"
— i.e. even the sign pattern of b_k off the Singer subsequence is
uncontrolled.

## 4. Liminf / all-N quantity (do not confuse with C*)

L := liminf_N (F(N) − √N)/N^{1/4}. Best all-N lower bound: Singer/Bose
+ Baker–Harman–Pintz prime gaps ⇒ F(N) ≥ √N − O(N^{21/80})
(Hou–Zhao intro, verified live). 21/80 = 0.2625 > 1/4, so this gives
only L ≥ −O(N^{1/80}): no finite lower bound on L is known; L = −∞
is consistent with current knowledge (prime-gap driven: between
consecutive prime squares the guaranteed construction lags √N by up
to the prime gap ~N^{21/80}). Any Layer-1/2 statement must therefore
be limsup/i.o. (upper bound for all large N vs C*), never a two-sided
coefficient for all N.

## 5. Reconciliation with workspace prior art

Singer-native N^{1/4}D ≈ 0.167–0.258 (~/workspace/inverse-path/d-term/
bulk-extension, falsification) is a *defect* measurement of Singer sets
against the near-extremal renewal profile, not a lower coefficient:
Singer excess is O(1), so its γ_N = (F−√N)/N^{1/4} guaranteed →0, and
the three-defect identity γ = 2√2/3 − [N^{1/4}D + (N^{1/4}/2)V] + o(1)
holds only on the profile class P*, which Singer fails. Positive
N^{1/4}D for Singer is consistent with C* possibly = 0; it does not
raise c_low. No contradiction.

## 6. Implication for Layer 1 / Layer 2 ambition

- Layer 1 (∃ε>0 uniform, coeff 2√2/3 − ε): the obstruction is purely
  proof-method (smoothing barrier at exactly 2√2/3), not truth. ε is
  not squeezed by constructions at all — in principle ε could be
  anything up to 2√2/3 (if C*=0). Classification constants are NOT
  decisive against a thin window, because there is no thin window:
  any ε > 0 proved is automatically consistent with all known
  constructions, with margin ≥ 2√2/3 − ε.
- Layer 2 (structure classification / Pareto frontier): near-extremal
  at coefficient near 2√2/3 may classify the empty set — no known
  family lives anywhere near the ceiling; the only known families
  sit at coefficient 0 with O(1) excess and non-renewal profiles.
  A classification theorem should be stated conditionally
  (IF γ_N → γ > 0 THEN profile …) or as an exclusion
  (no family with γ ∈ (2√2/3 − ε, 2√2/3]), not as describing
  existing extremals. The D/V/B frontier's endpoint γ=0 must
  accommodate Singer-type sets (N^{1/4}D ~0.2, γ→0) — frontier is
  not a single curve through Singer.
- Honest ceiling for ambition-setting: proving ε>0 breaks a method
  barrier; it does not approach the conjectured truth C*=0. The
  remaining gap after Layer 1 would still be ~0.94 wide.

## 7. Open sub-questions

1. Any c > 0 with F(N) ≥ √N + cN^{1/4} i.o.? (Unknown; even ω(1)
   excess i.o. unknown — Green #31 lower.)
2. Max cyclic gap in Singer sets: is G = ω(q) provable? G = ω(q^{3/2})
   would give c>0; even G/q → ∞ gives ω(1) excess. (Shakan-type
   dilate gaps are O(√p) scale, wrong regime.)
3. Finite liminf L? Equivalent-ish to prime gaps O(x^{1/2}) input or
   non-prime-power constructions filling between squares.
4. Is C* = 0 (Erdős) — the actual conjecture; coefficient methods
   (smoothing) provably cannot reach below 2√2/3, so new mechanism
   required, not finer certificates.

## Sources / verification status
Verified live 2026-12-10 (browser.open/search extracts):
- Tao catalog 5a page (full open): lower bound table `0 [Si38]`,
  Uma26 row, barrier-not-lower-bound warning.
  https://teorth.github.io/optimizationproblems/constants/5a.html
- erdosproblems.com/30 (full open via catalog link; stale upper record).
  https://www.erdosproblems.com/30
- Hou–Zhao arXiv:2607.01169 intro extract: ET 1/√2, Singer/Bose +
  Chowla (1−o(1))√N, BHP ⇒ F(N) ≥ √N − O(N^{21/80}), Green #31.
- Eberhard–Manners 2023 (combinatorics.org PDF extract): five
  best-known dense constructions + parameters.
- CHO25 / COT26 arXiv:2610.36207 extracts: b_∞ definition, Singer
  diam < k²−k, liminf b_k = −∞ possible.
Literature-reported (not independently re-derived): Shakan 2020 gap
2p/n−2 (via Green #32 summaries); Forey–Fresán–Kowalski 2023 group
examples. Leads/unrefereed: catalog *-marked certificates
(Mad26/Akw26/Var26/Nutz26) — upper side only, not used for c_low.
All excess asymptotics in §1 derived in-line above (elementary).
