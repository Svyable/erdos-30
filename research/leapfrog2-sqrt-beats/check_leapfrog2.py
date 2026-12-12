#!/usr/bin/env python3
"""Checker for Leapfrog2.lean claims.

Positive: Bose-Chowla construction (GF(p^2) discrete logs of alpha + c)
gives Sidon B, |B| = p, B subset [1, p^2-1], p > sqrt(p^2-1).
Falsifier: Bose margin p - sqrt(p^2-1) <= 1/p (vanishing; no fixed c).
Boundary: p = 2 (N = 3, h(3) = 2 > sqrt(3) by brute force);
Singer margin formula (p+1) - sqrt(p^2+p+1) > 1/3 for p >= 2,
and the p+1 / p^2+p+1 hypothesis is NOT discharged here.
"""
import itertools
import math
import sys
from fractions import Fraction

if not __debug__:
    # Guards must survive python3 -O: use explicit checks below.
    pass


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def gf_p2(p):
    # find irreducible x^2 + ux + v over Fp (no roots)
    for u in range(p):
        for v in range(p):
            if all((x * x + u * x + v) % p != 0 for x in range(p)):
                return u, v
    raise AssertionError("no irreducible quadratic")


def mul(p, u, v, a, b):
    # (a0 + a1 x)(b0 + b1 x), x^2 = -u x - v
    c0 = a[0] * b[0] - a[1] * b[1] * v
    c1 = a[0] * b[1] + a[1] * b[0] - a[1] * b[1] * u
    return (c0 % p, c1 % p)


def bose_set(p):
    u, v = gf_p2(p)
    elems = [(a, b) for a in range(p) for b in range(p) if (a, b) != (0, 0)]
    # primitive element: order p^2 - 1
    for g in elems:
        seen, cur = set(), (1, 0)
        for _ in range(p * p - 1):
            cur = mul(p, u, v, cur, g)
            seen.add(cur)
        if len(seen) == p * p - 1:
            break
    else:
        raise AssertionError("no primitive element")
    alpha = g
    # discrete logs: alpha^k for k in [0, p^2-2]
    log, cur = {}, (1, 0)
    for k in range(p * p - 1):
        log[cur] = k
        cur = mul(p, u, v, cur, alpha)
    B = sorted(log[((alpha[0] + c) % p, alpha[1])] + 1 for c in range(p))
    return B


def is_sidon(B):
    sums = {}
    for i, a in enumerate(B):
        for b in B[i:]:
            if a + b in sums:
                return False
            sums[a + b] = (a, b)
    return True


def main():
    for p in [2, 3, 5, 7, 11, 13]:
        B = bose_set(p)
        check(len(B) == p and len(set(B)) == p, f"card p={p}")
        check(all(1 <= b <= p * p - 1 for b in B), f"subset p={p}")
        check(is_sidon(B), f"Sidon p={p} B={B}")
        check(p > math.sqrt(p * p - 1), f"strict p={p}")
        margin = p - math.sqrt(p * p - 1)
        check(0 < margin <= 1 / p + 1e-12, f"Bose margin bound p={p}")
        # exact rational form: margin = 1/(p+sqrt(p^2-1)) < 1/(2p-1)
        check(margin < 1 / (2 * p - 1) + 1e-12, f"margin sharp p={p}")
        # Singer interface margin (conditional, formula only)
        sm = (p + 1) - math.sqrt(p * p + p + 1)
        check(sm > 1 / 3, f"Singer margin > 1/3 p={p}: {sm}")
        check(sm < Fraction(1, 2), f"Singer margin < 1/2 p={p}")
    # boundary brute h(3) = 2
    best = 0
    for r in range(4):
        for B in itertools.combinations([1, 2, 3], r):
            if is_sidon(list(B)):
                best = max(best, r)
    check(best == 2 and best > math.sqrt(3), "h(3)=2>sqrt3")
    # falsifier: no fixed c works for Bose margin (p large)
    check(10007 - math.sqrt(10007**2 - 1) < 1e-4, "Bose margin -> 0")
    print("PASS leapfrog2 checker (Bose strict, margin<=1/p, Singer formula>1/3, h(3))")
    return 0


if __name__ == "__main__":
    sys.exit(main())
