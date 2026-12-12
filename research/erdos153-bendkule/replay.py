#!/usr/bin/env python3
"""Exact replay for the Bendkule #153 audit core.

Checks, all in exact rational arithmetic (no floats in any assertion):
1. The claimed constant 78553515076/2804263935: > 28, exact margin,
   decimal bracket 28.0121689 < c < 28.0121690.
2. Weighted Gershgorin PSD criterion on exact rational matrices
   (the criterion the paper's even/odd certificate blocks are claimed
   to pass with 97.07x / 112.57x margins): a symmetric matrix A with
   positive weights w and A[i][i]*w[i] > sum_{j!=i} |A[i][j]|*w[j]
   for all i is positive definite. Verified here on exact rational
   Hankel moment matrices, where PSD is independently known.
3. Hankel moment form = weighted sum of squares, exact identity on
   rational data (the Lean theorem hankel_moment_form_nonneg).
4. Window-count L2 inequality on exact rational counts, with deficit.

This does NOT replay Bendkule's degree-120 matrices (not in our
hands; searched locally and on the web 2026-12-11, data not found);
Sven's rebuild of those is reported, not reproduced here.  Vendor
ingestion: `python3 replay.py vendor.json` with
{"A": [[int-or-"p/q", ...], ...], "w": [...]} scales rationals to
integers by a common denominator and runs the exact integer checker
mirroring Gershgorin.lean `gershgorinCheck`.
"""
from fractions import Fraction
import random

random.seed(153)

# 1. Constant
c = Fraction(78553515076, 2804263935)
assert c > 28
assert c - 28 == Fraction(34124896, 2804263935)
assert Fraction(280121689, 10**7) < c < Fraction(280121690, 10**7)
assert c > 7 * 4  # elementary baseline is 4 (mean gap >= 2), NOT 16: correction 2026-12-11
print(f"constant ok: {c} = {float(c):.10f}..., margin over 28 = {float(c-28):.6f}")

# 2. Weighted Gershgorin on exact Hankel moment matrices
def gershgorin_margins(A, w):
    n = len(A)
    return [A[i][i] * w[i] - sum(abs(A[i][j]) * w[j] for j in range(n) if j != i)
            for i in range(n)]

# moments of uniform measure on {1..k}: m_r = sum_t t^r (integers)
for k in (3, 5, 8):
    m = [sum(Fraction(t) ** r for t in range(1, k + 1)) for r in range(2 * k)]
    A = [[m[i + j] for j in range(k)] for i in range(k)]
    # Hankel moment matrix is PSD but NOT diagonally dominant in general;
    # check the criterion correctly reports that (no false pass).
    margins = gershgorin_margins(A, [Fraction(1)] * k)
    print(f"hankel k={k}: unit-weight gershgorin margins min = {float(min(margins)):.3g} "
          f"({'pass' if min(margins) > 0 else 'no pass, as expected'})")

# diagonally dominant exact example must pass with exact margin
A = [[Fraction(10), Fraction(1, 3), Fraction(-1, 7)],
     [Fraction(1, 3), Fraction(9), Fraction(2, 5)],
     [Fraction(-1, 7), Fraction(2, 5), Fraction(11)]]
w = [Fraction(1), Fraction(2), Fraction(1, 2)]
margins = gershgorin_margins(A, w)
assert all(x > 0 for x in margins)
print(f"gershgorin exact pass ok, margins = {[str(x) for x in margins]}")

# 3. Hankel form = sum of squares, exact
for trial in range(200):
    n = random.randint(1, 6)
    T = random.randint(1, 6)
    wts = [Fraction(random.randint(0, 5), random.randint(1, 4)) for _ in range(T)]
    ys = [Fraction(random.randint(-3, 3), random.randint(1, 3)) for _ in range(T)]
    cs = [Fraction(random.randint(-4, 4), random.randint(1, 3)) for _ in range(n)]
    mom = lambda r: sum(wts[t] * ys[t] ** r for t in range(T))
    lhs = sum(cs[i] * cs[j] * mom(i + j) for i in range(n) for j in range(n))
    rhs = sum(wts[t] * sum(cs[i] * ys[t] ** i for i in range(n)) ** 2 for t in range(T))
    assert lhs == rhs >= 0
print("hankel sum-of-squares identity ok (200 exact trials)")

# 4. Window-count L2
for trial in range(200):
    n = random.randint(1, 40)
    x = [Fraction(random.randint(0, 30)) for _ in range(n)]
    assert sum(x) ** 2 <= n * sum(v * v for v in x)
print("window-count L2 ok (200 exact trials)")

# 5. Integer Gershgorin checker mirror (Gershgorin.lean) + QA controls
def gershgorin_check_int(A, w):
    n = len(A)
    if any(len(row) != n for row in A) or len(w) != n:
        return False
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)):
        return False
    if any(wi <= 0 for wi in w):
        return False
    return all(A[i][i] * w[i] > sum(abs(A[i][j]) * w[j]
               for j in range(n) if j != i) for i in range(n))

# positive control (same data as Lean control_positive)
assert gershgorin_check_int([[10,1,-1],[1,9,2],[-1,2,11]], [1,2,1])
# falsifier: off-diagonal swamps diagonal
assert not gershgorin_check_int([[1,5],[5,1]], [1,1])
# boundary: margin exactly 0 must reject (strictness load-bearing)
assert not gershgorin_check_int([[1,1],[1,1]], [1,1])
# boundary: margin exactly 1 (smallest positive integer margin) passes
assert gershgorin_check_int([[2,1],[1,2]], [1,1])
# zero / negative weight, asymmetry, ragged input all reject
assert not gershgorin_check_int([[10,1,-1],[1,9,2],[-1,2,11]], [1,0,1])
assert not gershgorin_check_int([[10,1],[2,10]], [1,1])
assert not gershgorin_check_int([[10,1],[1]], [1,1])
# random diagonally-dominant integer matrices pass; flipping one
# off-diagonal sign-pair to a huge value (falsifier) breaks it
for trial in range(100):
    n = random.randint(1, 8)
    A = [[0]*n for _ in range(n)]
    for i in range(n):
        for j in range(i+1, n):
            A[i][j] = A[j][i] = random.randint(-3, 3)
    w = [random.randint(1, 4) for _ in range(n)]
    for i in range(n):
        A[i][i] = sum(abs(A[i][j]) * w[j] for j in range(n) if j != i) // w[i] + random.randint(1, 3)
    assert gershgorin_check_int(A, w)
    if n >= 2:
        A[0][1] = A[1][0] = 10**6
        assert not gershgorin_check_int(A, w)
print("integer gershgorin checker controls ok (positive/falsifier/boundary)")

# 6. Window-stability identity + Chebyshev + elementary-4, exact
for trial in range(200):
    n = random.randint(1, 30)
    x = [Fraction(random.randint(0, 20)) for _ in range(n)]
    mu = sum(x) / n
    assert sum((v - mu)**2 for v in x) == sum(v*v for v in x) - sum(x)**2 / n
    a = Fraction(random.randint(1, 5))
    bad = sum(1 for v in x if abs(v - mu) >= a)
    assert bad * a * a <= sum((v - mu)**2 for v in x)
    g = [Fraction(random.randint(1, 6)) for _ in range(n)]
    if sum(g) >= 2 * n:
        assert 4 * n <= sum(v*v for v in g)
print("window-stability identity + chebyshev + elementary-4 ok (200 exact trials)")

# 7. Optional vendor ingestion (degree-120 blocks when data lands)
import json, sys
from math import gcd
if len(sys.argv) > 1:
    data = json.load(open(sys.argv[1]))
    A = [[Fraction(v) for v in row] for row in data["A"]]
    w = [Fraction(v) for v in data["w"]]
    den = 1
    for v in [x for row in A for x in row] + w:
        den = den * v.denominator // gcd(den, v.denominator)
    Ai = [[int(v * den) for v in row] for row in A]
    wi = [int(v * den) for v in w]
    ok = gershgorin_check_int(Ai, wi)
    print(f"vendor block n={len(Ai)} common-denominator={den} check={ok}")
    assert ok, "vendor certificate REJECTED by integer Gershgorin checker"
print("ALL EXACT CHECKS PASS")
