"""Exact computation: Joint-2 anchored-window joint count.

J(A,S,W) = sum_{s in S} C(|A cap [s,s+W]|, 2), anchors S determined by
endpoint clusters.  Checks, all exact:
 1. Homometric pair {0,1,4,10,12,17} / {0,1,8,11,13,17}: identical lag
    multisets, anchored counts 3 != 2 at S={0,13}, W=4; sliding-window
    counts (all translates, translation-invariant) identical for all W.
 2. Pair-multiplicity identity J = sum over short pairs of mu_S(x,y),
    and budget J <= |S|*W, on Bose-Chowla / greedy Sidon sets.
 3. Anchored table at endpoint anchors, W ~ sqrt(N), N^(3/4):
    J/(|S|*W) is small -- naive budget is loose at standard scales.
Evidence/spec only; no coefficient/delta/excess claimed.
"""
import bisect, json
from collections import Counter
from itertools import combinations

# Bose-Chowla / greedy constructions as in research/joint2-middle/budget_check.py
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

def anchored(A, anchors, W):
    tot = 0
    for s in anchors:
        n = bisect.bisect_right(A, s + W) - bisect.bisect_left(A, s)
        tot += n * (n - 1) // 2
    return tot

def check_sidon(A, label):
    ds = [y - x for x, y in combinations(A, 2)]
    assert len(ds) == len(set(ds)), label

# 1. Homometric witness
exA, exB = [0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]
check_sidon(exA, "exA"); check_sidon(exB, "exB")
lags = lambda A: Counter(y - x for x, y in combinations(A, 2))
assert lags(exA) == lags(exB)
assert anchored(exA, [0, 13], 4) == 3 and anchored(exB, [0, 13], 4) == 2
for W in range(1, 18):  # sliding all translates: lag-only, must agree
    assert anchored(exA, range(-W, 18), W) == anchored(exB, range(-W, 18), W)
print("homometric: lags equal, anchored 3 != 2, sliding equal all W")

# 2/3. Anchored table + identity + budget
rows = []
for label, A in [("bose-chowla p=101", bose_chowla(101)),
                 ("bose-chowla p=199", bose_chowla(199)),
                 ("greedy m=80", greedy(80))]:
    check_sidon(A, label)
    N = max(A); X = int(round(N ** 0.75 / 2))
    L = [a for a in A if a <= X]; R = [a for a in A if a >= N - X]
    for scale in (0.5, 0.75):
        W = int(round(N ** scale))
        anchors = sorted(set(L + [r - W for r in R]))
        J = anchored(A, anchors, W)
        # pair-multiplicity identity
        Jpairs = sum(sum(1 for s in anchors if s <= x and y <= s + W)
                     for x, y in combinations(A, 2) if y - x <= W)
        assert J == Jpairs, (label, W, J, Jpairs)
        assert J <= len(anchors) * W, (label, W)
        rows.append(dict(label=label, N=N, W=W, anchors=len(anchors), J=J,
                         ratio=round(J / (len(anchors) * W), 4)))
        print(rows[-1])
print(json.dumps(rows, indent=1))
