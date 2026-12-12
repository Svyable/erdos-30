"""Exact computation: Joint2 budget threshold (strip / weighted / floor).

Checks, all exact integer arithmetic (Sidon asserted):
 1. Strip budget: J_mid <= B_strip <= B, endpoint and all-A anchors,
    strip = owner locations x in [X-W, N-X] (middle-touching range).
 2. Weighted budget, exact integer weights
    w_beta(a) = floor(10^6 * ((min(a,N-a)+X)/N)^(-beta)), all-A
    anchors: J_w <= B_w asserted, ratio printed per beta
    (beta>0 endpoint-heavy, beta<0 middle-heavy, beta=0 uniform).
 3. Cluster floor |C| * #{d <= W-diam(C), d not spent} <= B for
    endpoint clusters C = L, {r-W : r in R}; threshold occupancy
    m* = least m with |S|*C(m,2) > floor, vs actual max anchored
    window occupancy and Sidon cap sqrt(2W).
 4. Occupancy cap C(M_d,2) <= W-d for all d, all-A anchors.
 5. Homometric witness weighted sensitivity (identical lag
    multisets, weighted counts differ).
Reading (evidence only, no rate/delta/coefficient claimed):
THRESHOLD.md.  Lean: ThresholdBudget.lean.
"""
import bisect, math
from fractions import Fraction
from itertools import combinations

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



def strip_budget(A, S, W, spent, lo, hi):
    S = sorted(set(S))
    def mu(x, d):
        return bisect.bisect_right(S, x) - bisect.bisect_left(S, x + d - W)
    total = 0
    for d in range(1, W + 1):
        if d in spent:
            continue
        cand = {lo, hi}
        for s in S:
            for c in (s, s + W - d + 1):
                if lo <= c <= hi:
                    cand.add(c)
        total += max(mu(x, d) for x in cand)
    return total

rows = []
for label, A in [("bose-chowla p=199", bose_chowla(199)),
                 ("bose-chowla p=401", bose_chowla(401)),
                 ("greedy m=80", greedy(80))]:
    check_sidon(A, label)
    N = max(A); X = int(round(N ** 0.75 / 2)); W = int(round(N ** 0.75))
    L = [a for a in A if a <= X]; R = [a for a in A if a >= N - X]
    Mset = set(A) - set(L) - set(R)
    spent = set()
    for C in (L, R):
        for x, y in combinations(C, 2):
            if y - x <= W:
                spent.add(y - x)
    pairs_mid = [(x, y) for x, y in combinations(A, 2)
                 if y - x <= W and (x in Mset or y in Mset)]
    for name, S in [("endpoint-pt", sorted(set(L + [r - W for r in R]))),
                    ("all-A", A)]:
        Md = max_mults(S, W)
        B = sum(Md[d] for d in range(1, W + 1) if d not in spent)
        def mu(x, y, S=S):
            return bisect.bisect_right(S, x) - bisect.bisect_left(S, y - W)
        Jmid = sum(mu(x, y) for x, y in pairs_mid)
        Bstrip = strip_budget(A, S, W, spent, X - W, N - X)
        assert Jmid <= Bstrip <= B, (label, name, Jmid, Bstrip, B)
        row = dict(label=label, kind="strip", anchors=name, W=W,
                   Jmid=Jmid, B=B, Bstrip=Bstrip,
                   ratio=round(Jmid / B, 4),
                   ratio_strip=round(Jmid / Bstrip, 4))
        rows.append(row); print(row)
    Md = max_mults(A, W)
    for d in range(1, W + 1):
        assert Md[d] * (Md[d] - 1) // 2 <= W - d, (label, d, Md[d])
    print(label, "occupancy cap C(M_d,2) <= W-d verified for all d")
    for beta in (-1.0, -0.5, -0.25, 0.0, 0.25, 0.5, 1.0):
        w = {a: int(10**6 * ((min(a, N - a) + X) / N) ** (-beta))
             for a in A}
        pref = [0]
        for a in A:
            pref.append(pref[-1] + w[a])
        def muw(x, y):
            i = bisect.bisect_left(A, y - W)
            j = bisect.bisect_right(A, x)
            return pref[j] - pref[i]
        Jw = sum(muw(x, y) for x, y in pairs_mid)
        Bw = 0
        for d in range(1, W + 1):
            if d in spent:
                continue
            length = W - d; j = 0; best = 0
            for i, a in enumerate(A):
                if j < i:
                    j = i
                while j < len(A) and A[j] <= a + length:
                    j += 1
                if pref[j] - pref[i] > best:
                    best = pref[j] - pref[i]
            Bw += best
        assert Jw <= Bw, (label, beta, Jw, Bw)
        row = dict(label=label, kind="weighted", beta=beta,
                   ratio=round(float(Fraction(Jw, Bw)), 4))
        rows.append(row); print(row)
    S = sorted(set(L + [r - W for r in R]))
    Md = max_mults(S, W)
    B = sum(Md[d] for d in range(1, W + 1) if d not in spent)
    max_occ = max(bisect.bisect_right(A, s + W) - bisect.bisect_left(A, s)
                  for s in S)
    for cname, C in [("L", L), ("R-W", [r - W for r in R])]:
        if not C:
            continue
        diam = max(C) - min(C)
        lags = [d for d in range(1, W - diam + 1) if d not in spent]
        floor = len(C) * len(lags)
        assert floor <= B, (label, cname, floor, B)
        m = 0
        while len(S) * m * (m - 1) // 2 <= floor:
            m += 1
        row = dict(label=label, kind="floor", cluster=cname,
                   cluster_size=len(C), diam=diam, floor=floor, B=B,
                   floor_over_B=round(floor / B, 4), S=len(S),
                   m_star=m, max_window_occ=max_occ,
                   sidon_occ_cap=round(math.sqrt(2 * W), 1))
        rows.append(row); print(row)

def weighted_count(A, S, W, w):
    return sum(w[s] for s in S for x, y in combinations(A, 2)
               if s <= x and y <= s + W)
exA, exB = [0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]
check_sidon(exA, "exA"); check_sidon(exB, "exB")
lagsA = sorted(y - x for x, y in combinations(exA, 2))
lagsB = sorted(y - x for x, y in combinations(exB, 2))
assert lagsA == lagsB
wa = weighted_count(exA, [0, 13], 4, {0: 2, 13: 1})
wb = weighted_count(exB, [0, 13], 4, {0: 2, 13: 1})
assert wa != wb, (wa, wb)
print("homometric weighted counts differ:", wa, "!=", wb,
      "(identical lag multisets)")
print("all threshold checks passed")
