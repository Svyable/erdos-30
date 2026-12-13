# Paired-lag tail transport: exact endpoint formula

**Lean:** owner equivalence, mixed charge removal, positive support, row dissipation,
and injection into ordered actual upper endpoints. **Written and exactly replayed:**
the finite aggregate and top-strip capacity below. No uniform defect gap or coefficient
improvement is claimed.

Let A be a finite strong Sidon subset of integers (repeated summands count). Let Δ be
its positive lags, with unique lower and upper endpoints u(h), v(h). Fix a missing
positive t and choose anchors b in A with x=b+t in [N−W,N], where A≤N and 0≤L≤W.
For the complete rows x+a=c+d, a,c,d∈A, count each distinct child once.

For h>0, c=x+h is a child iff h,h+t∈Δ and u(h+t)=b. The other child is u(h)
and the parent is v(h). This is an exact search over pairs of actual lag owners.
After subtracting the one-sided mixed charge, this child contributes precisely

    ( min(v(h+t), v(h)) − (b+t+L) )_+.

Thus the unlocated pair histogram is insufficient: it does not say where the two
upper endpoints lie. Fixing t, record both endpoints in order. They cannot
coincide, since then their two lower endpoints would differ by t; for the same
reason the two lower endpoints differ. The directed upper pair fixes the signed
difference of those lower endpoints, so strong Sidon fixes the lower pair and h.
This proves injection, not merely a cardinal estimate on labels.

Write E for the sum of retained contributions, and m(s)=#(A∩(s,N]). The injection
gives the independent finite scale bound

    E ≤ ∫[N−W+L,N] m(s)(m(s)−1) ds
      ≤ (W−L) m(N−W+L)(m(N−W+L)−1).

The integral is a finite integer-layer sum. For W≈κN^(3/4), any route asking for
E≥ηW√N must produce a top strip with m not o(N^(1/4)); the paired-lag overlap
alone cannot establish this. No claim that the near-extremal profiles have
small m, or that large m supplies the positive lower bound.

More exactly, write M for weight of every forward mark whose h is missing,
F for forward marks with no parent row, K for mixed charge, and D for total
row dissipation (all at the fixed anchor). Then M+K=F+D: parent weight
minus child weight also equals M−F, and by row summation equals D−K.
D≥0 and is exactly L on each row with distinct children both above x+L.
The former clipped tail transport follows by discarding D, but this formula
records the sign and exact amount of the loss. Across the fixed anchors the
M charges inject into missing h≤W. It remains necessary to control the same-set
sign of F+D−K or of the child-only retained net in the actual extremal profile.

## Real same-lag control

Use the same Bose set and its reflection in [0,N]. These are genuine Sidon sets
with identical lag multiset, not formal pair systems. Take
W=floor(N^(3/4)), L=floor(W/4), t=p+1 (a missing lag), all admissible anchors.
Replay selects the first primitive element in digit order with nonzero extension
coordinate and computes all rows from exact integer sums.

| p | N | W | E forward | E reflection |
|---|---:|---:|---:|---:|
| 11 | 119 | 36 | 16 | 0 |
| 101 | 10199 | 1014 | 144 | 251 |
| 199 | 39599 | 2807 | 0 | 650 |
| 401 | 160799 | 8029 | 0 | 6935 |

This falsifies determination of E by the full unlocated lag set even at the
intended W scale, not a uniform statement on profile-tight Sidon families.

## Reproduce

    lean -DwarningAsError=true research/paired-lag-tail/PairedLagTail.lean
    python3 research/paired-lag-tail/replay.py
    python3 -O research/paired-lag-tail/replay.py

Lean 4.35.0-rc2, core-only; thirteen named transitive axiom audits (standard axioms only).
No source from PR #74 imported; this is a complementary finite algebra donor.

## Movable anchors and nested leakage

For matched h,h+t>0 put q=u(h)−u(h+t) and u=(h−L)_+. The forward and
reflected retained weights are (u−(t−q)_+)_+ and (u−q_+)_+ respectively,
using their own anchors and no common boundary. Their sum can fall
below u only when 0<q<t: the two lag intervals are strictly nested.
End gaps q and t−q have distinct actual owners. Distinct nested rows
cannot share or swap these gaps, by uniqueness of their ordered endpoints.
Lean certifies injection into Fin(floor((t−1)/2)) via min(q,t−q).

The per-row deficit is at most that price, so writing m=floor((t−1)/2),
the total movable deficit is at most m(m+1)/2 ≤ t²/8. This is an
aggregate written result verified by the checker, not a common-strip lower
bound. In fact A={0,h+1,Q,Q+h}, h=floor(Q^(3/4)), Q≫h and t=1, gives
full movable retention h at L=0 but the two required upper endpoints
h+1 and Q+h cannot fit in any common interval of width O(h).
The family is verified strong Sidon, not a near-extremal counterexample.
