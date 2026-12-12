"""Exact computation: sharper anchored budget J_mid <= sum_{d<=W, d not spent} M_d.

M_d = max_x mu_S(x, x+d) = max number of anchors in any interval of
length W-d.  Checks, all exact (Sidon asserted, identities asserted):
 1. J (window occupancy form) = sum over short pairs of mu_S.
 2. J_mid <= B := sum_{d in [1,W] \\ spent} M_d, J <= B_full, and the
    exact slack split B = J_mid + unseen-lag slack + location-gap slack
    (Lean: sharpBudget_eq_middleCount_add_slack).
 3. Anchor/width search: endpoint-point, left-only, all-A, middle-point,
    endpoint+middle and grid anchors x W ~ N^alpha, alpha in
    {.5,.625,.75,.875}, on Bose-Chowla / greedy Sidon sets; plus the
    endpoint-anchor scaling trend at alpha=.75 for p=101,199,401.
Reading (evidence only, no rate/delta/coefficient claimed): the sharper
budget improves on naive |S|*W by a large factor, but at endpoint-point
anchors J_mid/B stays <= 0.10 at alpha=.75 across p=101,199,401, with
slack overwhelmingly from the location gap; uniform grid anchors are
tightest in the grid (ratio up to 0.89) but are nearly lag-only
(mu varies by <=1 with location), i.e. tightness is bought by giving
up the location sensitivity that motivated anchoring.  A Joint-1 demand D firing the dichotomy must
exceed B, i.e. beat the actual J_mid of these families by factor B/J_mid.
"""
import bisect, math
from itertools import combinations


# Bose-Chowla / greedy constructions as in research/joint2-anchored/anchored_check.py
def bose_chowla(p):
    for a in range(p):
        for b in range(1, p):
            if all((x * x + a * x + b) % p for x in range(p)):
                break
        else:
            continue
        break
    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1] * b) % p,
                (u[0] * v[1] + u[1] * v[0] - u[1] * v[1] * a) % p)
    M = p * p - 1
    fac = []; m = M; d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    def pw(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    theta = None
    for x in range(p):
        for y in range(p):
            u = (x, y)
            if u == (0, 0):
                continue
            if all(pw(u, M // q) != (1, 0) for q in fac):
                theta = u; break
        if theta:
            break
    log = {}; cur = (1, 0)
    for e in range(M):
        log[cur] = e; cur = mul(cur, theta)
    return sorted(log[((theta[0] + i) % p, theta[1])] for i in range(p))


def greedy(m):
    A = []; diffs = set(); x = 0
    while len(A) < m:
        if all((x - a) not in diffs for a in A):
            for a in A:
                diffs.add(x - a)
            A.append(x)
        x += 1
    return A


def check_sidon(A, label):
    ds = [y - x for x, y in combinations(A, 2)]
    assert len(ds) == len(set(ds)), label


def max_mults(S, W):
    """M_d for d=1..W: max anchors in an interval of length W-d.
    Via min span of k consecutive anchors (exact)."""
    S = sorted(set(S))
    n = len(S)
    min_span = [0] * (n + 1)  # min_span[k] for k>=1; min_span[0]=-inf sentinel
    min_span[0] = -10**18
    for k in range(1, n + 1):
        min_span[k] = min(S[i + k - 1] - S[i] for i in range(n - k + 1))
    # M_d antitone in d; walk k down as length W-d shrinks
    out = {}
    k = n
    for d in range(1, W + 1):
        length = W - d
        while k > 0 and min_span[k] > length:
            k -= 1
        out[d] = k
    return out


def analyze(A, S, W, L, R, Mset):
    S = sorted(set(S))
    # J in window-occupancy form
    J_occ = 0
    for s in S:
        n = bisect.bisect_right(A, s + W) - bisect.bisect_left(A, s)
        J_occ += n * (n - 1) // 2
    def mu(x, y):
        return bisect.bisect_right(S, x) - bisect.bisect_left(S, y - W)
    pairs = [(x, y) for x, y in combinations(A, 2) if y - x <= W]
    J = sum(mu(x, y) for x, y in pairs)
    assert J == J_occ, (J, J_occ)
    mid = [p for p in pairs if p[0] in Mset or p[1] in Mset]
    Jmid = sum(mu(x, y) for x, y in mid)
    spent = set()
    for C in (L, R):
        for x, y in combinations(sorted(C), 2):
            if y - x <= W:
                spent.add(y - x)
    Md = max_mults(S, W)
    # spot-check M_d against brute force over candidate locations
    for d in {1, max(1, W // 2), W}:
        brute = max((mu(x, x + d) for x in range(-W, max(A) + 1)), default=0) \
            if max(A) <= 20000 else None
        if brute is not None:
            assert Md[d] == brute, (d, Md[d], brute)
    B = sum(Md[d] for d in range(1, W + 1) if d not in spent)
    Bfull = sum(Md.values())
    assert Jmid <= B and J <= Bfull
    assert B <= (W - len(spent)) * len(S) <= W * len(S)
    owned = {y - x for x, y in mid}
    assert not (owned & spent)
    unseen = sum(Md[d] for d in range(1, W + 1)
                 if d not in spent and d not in owned)
    locgap = sum(Md[y - x] - mu(x, y) for x, y in mid)
    assert B == Jmid + unseen + locgap, (B, Jmid, unseen, locgap)
    return dict(S=len(S), J=J, Jmid=Jmid, B=B, Bfull=Bfull,
                naive=len(S) * W, spent=len(spent),
                unseen=unseen, locgap=locgap,
                ratio=round(Jmid / B, 4) if B else None,
                B_over_naive=round(B / (len(S) * W), 4),
                unseen_frac=round(unseen / B, 4) if B else None,
                locgap_frac=round(locgap / B, 4) if B else None)


# Grid anchors are nearly lag-only: mu_S(x,x+d) varies by <=1 in x.
for step in (7, 101):
    S = list(range(-5000, 9000, step))
    for W, d in ((1008, 500), (2793, 100)):
        vals = {bisect.bisect_right(S, x) - bisect.bisect_left(S, x + d - W)
                for x in range(0, 4000)}  # interior: no grid-edge effect
        assert max(vals) - min(vals) <= 1, (step, W, d, vals)
print("grid anchors: mu variation in x <= 1 (nearly lag-only)")

rows = []
families = [("bose-chowla p=101", bose_chowla(101), (0.5, 0.625, 0.75, 0.875)),
            ("bose-chowla p=199", bose_chowla(199), (0.5, 0.625, 0.75, 0.875)),
            ("greedy m=80", greedy(80), (0.5, 0.625, 0.75, 0.875)),
            ("bose-chowla p=401", bose_chowla(401), (0.75,))]
for label, A, alphas in families:
    check_sidon(A, label)
    N = max(A)
    X = int(round(N ** 0.75 / 2))
    L = [a for a in A if a <= X]
    R = [a for a in A if a >= N - X]
    Mset = set(A) - set(L) - set(R)
    for alpha in alphas:
        W = int(round(N ** alpha))
        step = max(1, int(round(math.sqrt(N))))
        schemes = {
            "endpoint-pt": L + [r - W for r in R],
            "left-only": L,
            "all-A": A,
            "middle-pt": sorted(Mset),
            "endpoint+middle": L + [r - W for r in R] + sorted(Mset),
            "grid": list(range(0, N + 1, step)),
        }
        if label.endswith("p=401"):
            schemes = {k: schemes[k] for k in ("endpoint-pt", "all-A", "middle-pt")}
        for name, S in schemes.items():
            r = analyze(A, S, W, L, R, Mset)
            row = dict(label=label, N=N, alpha=alpha, W=W, anchors=name, **r)
            rows.append(row)
            print(row)

best = max(rows, key=lambda r: r["ratio"])
print("tightest in grid:", best["label"], best["anchors"],
      "alpha", best["alpha"], "Jmid/B", best["ratio"])
print("endpoint-pt alpha=0.75 trend:",
      [(r["label"], r["ratio"], r["unseen_frac"]) for r in rows
       if r["anchors"] == "endpoint-pt" and r["alpha"] == 0.75])
