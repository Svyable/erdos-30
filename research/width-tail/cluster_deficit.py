#!/usr/bin/env python3
"""Exact computation (evidence only, not load-bearing):
greedy Sidon k-cluster family, max C-ALIGN shell deficit over
prefixes q in [1/2,1] and thresholds t, deficit =
#{a+b>t : a,b in prefix} - 2*|Delta(A) cap (t, 2 max prefix]|.
Clusters: s points greedily chosen (seeded) in intervals
[R^j L, R^j L + L), L = 20 m^2, maintaining global Sidon
(pair sums distinct).  Width W = max(A)/m^2, log W ~ k log R.
Observed: max deficit ~ 1.8-2.1 * m^2/k, i.e. Theta(m^2/log W),
not Theta(m^2/(log W)^2): the dyadic-shell square bound is not
sharp on this family; cross terms (top cluster x prefix) carry
the extra factor k.  No theorem is claimed from this computation.
"""
import bisect
import math
import random


def deficit_max(A):
    A = sorted(A)
    m = len(A)
    diffs = sorted({a - b for a in A for b in A if a > b})
    best = (-10**18, None)
    for qn in range(math.ceil(m / 2), m + 1):
        P = A[:qn]
        S = 2 * max(P)
        sums = sorted(a + b for a in P for b in P)
        for t in sorted(set(sums + diffs + [0, S])):
            if t > S:
                continue
            tail = len(sums) - bisect.bisect_right(sums, t)
            shell = bisect.bisect_right(diffs, S) - bisect.bisect_right(diffs, t)
            if tail - 2 * shell > best[0]:
                best = (tail - 2 * shell, (qn, t, tail, shell))
    return best


def greedy_cluster(k, s, R=3, seed=1):
    m = k * s
    L = 20 * m * m
    rng = random.Random(seed)
    A, sums = [], set()
    for j in range(k):
        T = int((R ** j) * L)
        chosen = 0
        while chosen < s:
            x = T + rng.randrange(L)
            if x in A:
                continue
            new = [x + a for a in A] + [2 * x]
            if len(set(new)) < len(new) or any(v in sums for v in new):
                continue
            A.append(x)
            sums.update(new)
            chosen += 1
    # verify Sidon
    ps = [x + y for i, x in enumerate(A) for y in A[i:]]
    assert len(ps) == len(set(ps))
    return sorted(A)


if __name__ == "__main__":
    print(f"{'k':>3} {'s':>3} {'m':>4} {'logW':>6} {'maxdef':>7} "
          f"{'def*k/m^2':>10} {'def*(logW)^2/m^2':>17}")
    for k, s in [(3, 12), (4, 12), (6, 8), (8, 8), (10, 6), (6, 12)]:
        A = greedy_cluster(k, s)
        m = len(A)
        logW = math.log(max(A) / m ** 2)
        best, arg = deficit_max(A)
        print(f"{k:>3} {s:>3} {m:>4} {logW:>6.2f} {best:>7} "
              f"{best * k / m ** 2:>10.3f} {best * logW ** 2 / m ** 2:>17.3f}"
              f"  arg(qn,t,tail,shell)={arg}")
