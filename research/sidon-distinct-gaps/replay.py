#!/usr/bin/env python3
"""Exact small-prime controls for the cyclic Bose–Chowla gap construction.

This is finite regression evidence, not a universal proof. Runs in Python -O too.
The mathematical chain requiring Lean remains documented in README.md.
"""
from itertools import combinations, combinations_with_replacement
from math import isqrt


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def primes_through(bound):
    return [p for p in range(2, bound + 1)
            if all(p % d for d in range(2, isqrt(p) + 1))]


def prime_divisors(n):
    return [p for p in primes_through(n) if n % p == 0]


def field_mul(u, v, p, nonsquare):
    a, b = u
    c, d = v
    return ((a*c + nonsquare*b*d) % p, (a*d + b*c) % p)


def field_pow(u, k, p, nonsquare):
    out = (1, 0)
    while k:
        if k & 1:
            out = field_mul(out, u, p, nonsquare)
        u = field_mul(u, u, p, nonsquare)
        k //= 2
    return out


def bose_modular_set(p):
    """Discrete-log Bose construction in F_p[s]/(s²-d), odd prime p."""
    d = next(i for i in range(2, p) if pow(i, (p-1)//2, p) == p-1)
    m = p*p - 1
    factors = prime_divisors(m)
    g = next((a,b) for a in range(p) for b in range(1,p)
             if all(field_pow((a,b), m//q, p, d) != (1,0) for q in factors))
    logs = {field_pow(g, k, p, d): k for k in range(m)}
    check(len(logs) == m, ("not primitive", p, g))
    B = sorted(logs[((g[0]+x)%p, g[1])] for x in range(p))
    check(len(set(B)) == p, ("repeated point", p))
    return m, B


def sidon(B, modulus=None):
    sums = [a+b for a,b in combinations_with_replacement(B, 2)]
    if modulus is not None:
        sums = [s % modulus for s in sums]
    return len(sums) == len(set(sums))


def run():
    samples = []
    for p in [3, 5, 7, 11, 13, 17, 19, 23, 29]:
        m, B = bose_modular_set(p)
        check(sidon(B, m), ("not modular Sidon", p, B))
        gaps = [(B[(i+1)%p] - B[i]) % m for i in range(p)]
        check(all(gaps) and len(set(gaps)) == p and sum(gaps) == m,
              ("bad positive distinct cyclic gaps", p, gaps))
        G = max(gaps)
        check(2*G >= 3*p-1, ("finite gap budget failed", p, G))
        cut_index = gaps.index(G)
        start = B[(cut_index + 1) % p]
        rotated = sorted(1+(b-start) % m for b in B)
        check(sidon(rotated, m) and sidon(rotated),
              ("rotation lost Sidon", p))
        check(min(rotated) == 1 and max(rotated) == m-G+1,
              ("incorrect cut span", p, rotated))
        N = p*p - (3*p-1)//2
        check(max(rotated) <= N, ("compressed interval fails", p, N))
        check(16*N < (4*p-3)**2, ("strict three-quarter margin fails", p, N))
        samples.append((p, m, G, N))

    bad = [0, 1, 2]
    bad_gaps = [1, 1, 6]
    check(not sidon(bad, 8), "modular-Sidon falsifier was accepted")
    check(len(set(bad_gaps)) < len(bad_gaps), "gap-repeat falsifier absent")
    # The converse is false: every cyclic adjacent gap can be distinct
    # even though the points have a nontrivial Sidon collision.
    converse_bad = [0, 1, 3, 6]
    converse_gaps = [1, 2, 3, 4]
    check(len(set(converse_gaps)) == 4, "converse witness gaps repeat")
    check(not sidon(converse_bad, 10), "converse witness unexpectedly Sidon")

    # Independent exhaustive finite controls for the distinct-gap budget.
    trials = 0
    for M in range(1, 13):
        for k in range(1, min(6, M) + 1):
            for D in combinations(range(1, M+1), k):
                s = sum(D)
                check(2*s + k*(k+1) <= 2*k*(M+1),
                      ("complement budget falsified", D, M))
                trials += 1
    print("PASS: Bose modular Sidon, rotation, distinct gaps, 3/4 threshold",
          len(samples), "odd prime examples")
    print("PASS: positive-gap budget exhaustive", trials, "finite sets")
    print("PASS: genuine non-Sidon counterexample and converse falsifier")
    for p, m, G, N in samples:
        print(f"  p={p:2} | modulus={m:3} | max gap={G:3} | N={N:3}")


if __name__ == "__main__":
    run()
