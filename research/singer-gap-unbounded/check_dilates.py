#!/usr/bin/env python3
"""Exact finite Singer dilation controls, NO claim of asymptotic growth.

All arithmetic is integer arithmetic. We construct GF(p^3) from a degree-three
irreducible polynomial over F_p with a primitive class x. A Singer set consists
of residues d (mod p^2+p+1) with trace(x^d)=0. Every nonzero modular
difference must occur once. A unit dilation preserves this property.

This checker tests samples p<=71; it does not prove the missing universal
large-gap hypothesis. Positive, falsifying, and boundary cases are explicit.
No 'assert' checks (which Python -O would disable).
"""
from math import gcd, isqrt


SAMPLES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)

# (original largest gap, optimized largest gap, first best unit)
EXPECTED = {
    2: (4, 4, 1),
    3: (6, 7, 2),
    5: (12, 14, 2),
    7: (19, 22, 10),
    11: (31, 48, 10),
    13: (34, 56, 16),
    17: (71, 91, 61),
    19: (71, 98, 65),
    23: (87, 128, 127),
    29: (88, 191, 131),
    31: (168, 209, 178),
    37: (157, 261, 10),
    41: (271, 326, 216),
    43: (114, 297, 319),
    47: (219, 342, 40),
    53: (260, 490, 208),
    59: (278, 522, 676),
    61: (229, 568, 131),
    67: (297, 601, 109),
    71: (309, 635, 751),
}


def ensure(test, reason):
    if not test:
        raise ValueError(reason)


def factors(n):
    result = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        result.append(n)
    return result


def mul(u, v, p, poly):
    a, b, c = poly
    w = [0] * 5
    for i in range(3):
        for j in range(3):
            w[i + j] += u[i] * v[j]
    # Quotient by x^3+a*x^2+b*x+c.
    for i in (4, 3):
        z = w[i] % p
        w[i - 1] -= a * z
        w[i - 2] -= b * z
        w[i - 3] -= c * z
    return tuple(z % p for z in w[:3])


def power(x, n, p, poly):
    value = (1, 0, 0)
    while n:
        if n & 1:
            value = mul(value, x, p, poly)
        x = mul(x, x, p, poly)
        n //= 2
    return value


def largest_gap(points, modulus):
    s = sorted(points)
    gaps = [y - x for x, y in zip(s, s[1:])]
    gaps.append(s[0] + modulus - s[-1])
    ensure(sum(gaps) == modulus, "cyclic partition")
    return max(gaps), gaps


def singer(p):
    ensure(p >= 2 and not any(p % i == 0 for i in range(2, isqrt(p) + 1)),
           "not prime")
    order = p**3 - 1
    prime_factors = factors(order)
    x = (0, 1, 0)
    poly = None
    for a in range(min(p, 15)):
        if poly is not None:
            break
        for b in range(min(p, 15)):
            if poly is not None:
                break
            for c in range(1, min(p, 15)):
                # Cubic is irreducible iff it has no F_p-root.
                if any((r**3 + a*r*r + b*r + c) % p == 0 for r in range(p)):
                    continue
                test = (a, b, c)
                if all(power(x, order//ell, p, test) != (1, 0, 0)
                       for ell in prime_factors):
                    poly = test
                    break
    ensure(poly is not None, "no primitive cubic found")
    def trace(y):
        yp = power(y, p, p, poly)
        ypp = power(yp, p, p, poly)
        t = tuple((y[j] + yp[j] + ypp[j]) % p for j in range(3))
        ensure(t[1:] == (0, 0), "trace not in prime field")
        return t[0]
    trace_basis = [trace(e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    modulus = p*p+p+1
    y = (1, 0, 0)
    points = []
    for exponent in range(modulus):
        if sum(a*b for a, b in zip(y, trace_basis)) % p == 0:
            points.append(exponent)
        y = mul(y, x, p, poly)
    ensure(len(points) == p + 1, ("Singer card", p))
    ensure(len({(a-b) % modulus for a in points for b in points if a != b})
           == modulus-1, ("perfect difference", p))
    gap, gaps = largest_gap(points, modulus)
    ensure(len(set(gaps)) == p+1, ("distinct cyclic gaps", p))
    return modulus, points, gap


def best_dilate(p):
    modulus, points, original = singer(p)
    best = (-1, None, None)
    for u in range(1, modulus):
        if gcd(u, modulus) != 1:
            continue
        dilate = [(u * a) % modulus for a in points]
        gap, _ = largest_gap(dilate, modulus)
        if gap > best[0]:
            best = (gap, u, dilate)
    gap, unit, points = best
    ensure(gcd(unit, modulus) == 1, ("nonunit dilation", p))
    ensure(len({(a-b) % modulus for a in points for b in points if a != b})
           == modulus - 1, ("dilate lost perfect difference", p))
    return original, gap, unit, points, modulus


def unwrap_at_largest_gap(points, modulus):
    s = sorted(points)
    gaps = [s[i+1]-s[i] for i in range(len(s)-1)]
    gaps.append(s[0]+modulus-s[-1])
    i = gaps.index(max(gaps))
    start = s[(i+1) % len(s)]
    cut = sorted(1 + ((point-start) % modulus) for point in s)
    ensure(cut[0] == 1 and cut[-1] == modulus - max(gaps) + 1,
           "wrong cut endpoint")
    sums = [a+b for j, a in enumerate(cut) for b in cut[j:]]
    ensure(len(sums) == len(set(sums)), "cut not an integer Sidon set")
    return cut


def main():
    for p in SAMPLES:
        original, gap, unit, D, modulus = best_dilate(p)
        ensure((original, gap, unit) == EXPECTED[p],
               ("pre-registered output mismatch", p, original, gap, unit))
        cut = unwrap_at_largest_gap(D, modulus)
        N = p*p+p+2-gap
        ensure(len(cut) == p+1 and cut[-1] == N, "cut bounds/cardinality")
        print(f"p={p:2d} seedGap={original:3d} maxUnitGap={gap:3d} "
              f"unit={unit:3d} N={N:4d} SidonCard={len(cut):2d}")
        if p == 43:
            # A proposed universal initial Singer bound G>=3p is FALSE.
            ensure(original < 3*p, "expected counterexample to G>=3p")
        if p == 71:
            # 72 > sqrt(4479) + 5, since 67^2=4489>4479.
            ensure(N == 4479 and len(cut) == 72 and (72-5)**2 > N,
                   "numerical positive-excess witness")
            print("EXACT WITNESS: h(4479)>=72; h(4479)-sqrt(4479)>5")
    # Falsifier: multiplying by u=0 is NOT a permutation of Z/MZ.
    M, D, _ = singer(7)
    ensure(len({(0 * a) % M for a in D}) == 1 and len(D) == 8,
           "unit assumption essential")
    print("PASS: primitive cubic, perfect differences, unit dilates, "
          "cyclic cuts, Sidon sums, positive/falsifier/boundary checks.")


if __name__ == "__main__":
    main()
