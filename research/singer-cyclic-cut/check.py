#!/usr/bin/env python3
"""Exact finite falsifier controls for cyclic Sidon gap compression.

All checks run with Python assertions and explicit exceptions to remain
effective under python -O. Does not substitute for Lean proof.
"""
from itertools import combinations


def sidon_mod(D, m):
    seen = {}
    for i, a in enumerate(D):
        for b in D[i:]:
            s = (a + b) % m
            if s in seen:
                return False
            seen[s] = (a, b)
    return True


def sidon_int(D):
    seen = set()
    for i, a in enumerate(D):
        for b in D[i:]:
            if a + b in seen:
                return False
            seen.add(a + b)
    return True


def gaps(D, m):
    return [D[i + 1] - D[i] for i in range(len(D) - 1)] + [
        m + D[0] - D[-1]
    ]


def verify(D, m):
    if not sidon_mod(D, m):
        return False
    k = len(D)
    gs = gaps(D, m)
    if sum(gs) != m or len(gs) != len(set(gs)):
        raise AssertionError(("gap theorem falsified", D, m, gs))
    g = max(gs)
    if k * g < m + k * (k - 1) // 2:
        raise AssertionError(("distinct-gap budget falsified", D, m, gs))
    i = gs.index(g)
    start = D[(i + 1) % k]
    B = sorted(((x - start) % m) + 1 for x in D)
    if len(B) != k or max(B) > m - g + 1 or not sidon_int(B):
        raise AssertionError(("cyclic cut failed", D, m, gs, B))
    return True


checked = 0
for m in range(3, 15):
    for k in range(2, min(m, 5) + 1):
        for D in combinations(range(m), k):
            if verify(D, m):
                checked += 1
if checked < 30:
    raise AssertionError("too few Sidon controls")

for p, D in [(2, (0, 1, 3)), (3, (0, 1, 3, 9))]:
    m = p * p + p + 1
    if len(D) != p + 1 or not verify(D, m):
        raise AssertionError(("Singer instance invalid", p, D))
    gs = gaps(D, m)
    g = max(gs)
    if g < p + 1 or g < (3 * p) // 2 + 1:
        raise AssertionError(("Singer gap deficient", p, gs))
    N = p * p - p // 2 + 1
    if m - g + 1 > N:
        raise AssertionError(("Singer compression deficient", p, gs))

# Falsifier: absent Sidon, circular gaps need not be distinct.
D = (0, 1, 2, 3)
if sidon_mod(D, 8) or len(set(gaps(D, 8))) == len(D):
    raise AssertionError("negative control unexpectedly passed")

print(f"PASS: {checked} exhaustive modular Sidon controls, p=2,3 Singer, negative control")
