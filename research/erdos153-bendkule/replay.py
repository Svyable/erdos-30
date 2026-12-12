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
hands); Sven's rebuild of those is reported, not reproduced here.
"""
from fractions import Fraction
import random

random.seed(153)

# 1. Constant
c = Fraction(78553515076, 2804263935)
assert c > 28
assert c - 28 == Fraction(34124896, 2804263935)
assert Fraction(280121689, 10**7) < c < Fraction(280121690, 10**7)
assert c > 16  # classical Cauchy-Schwarz constant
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
print("ALL EXACT CHECKS PASS")
