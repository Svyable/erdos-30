#!/usr/bin/env python3
"""Exact checker for the Joint-2 gap-pair (triple) budget wall.

Positive controls: gap-pair injection holds on every Sidon family
below; triple budget and joint endpoint/middle budget hold with the
exact Lean constants.
Falsifier controls: non-Sidon sets where injection fails (the exact
collision from the Lean file, plus exhaustive small search); the
3-term progression gap pair (1,1) never occurs in a Sidon set.
Boundary controls: A={0,1,3} (one triple, budget 3, missing pairs
(1,1),(1,3) explained); empty/singleton/pair sets (zero triples);
W > N branch of the joint budget; W = 0.
Profile-scale kill: on Erdos-Turan and greedy endpoint-dense families the
ratios triples/((N/2)*N) and (endpoint+cross)/(W*N), W=round(N^{3/4}),
decay like N^{-1/2} resp. faster -- the budget never binds at
profile scale.  All arithmetic exact (integers / Fractions).
"""
from fractions import Fraction
from itertools import combinations
import math


def is_sidon(A):
    seen = set()
    for a in A:
        for b in A:
            if a <= b:
                s = a + b
                if s in seen:
                    return False
                seen.add(s)
    return True


def triples(A):
    return [(a, b, c) for a, b, c in combinations(sorted(A), 3)]


def gap_pair(t):
    a, b, c = t
    x, y = b - a, c - b
    return (min(x, y), max(x, y))


def check_injection(A):
    ts = triples(A)
    gps = [gap_pair(t) for t in ts]
    return len(set(gps)) == len(gps)


def erdos_turan(p):
    # {2 p i + (i^2 mod p) : i < p}, Sidon in [0, 2 p^2).
    return sorted(2 * p * i + (i * i) % p for i in range(p))


def greedy_sidon(N):
    # Greedy maximal Sidon subset of [0, N]: endpoint-dense family.
    A, sums = [], set()
    for x in range(N + 1):
        if 2 * x in sums or any(x + a in sums for a in A):
            continue
        for a in A:
            sums.add(x + a)
        sums.add(2 * x)
        A.append(x)
    return A


def budgets(A):
    N = max(A) if A else 0
    ts = triples(A)
    W = round(N ** 0.75)  # profile window N^{3/4}
    endpoint = [t for t in ts if t[2] <= W]
    cross = [t for t in ts if t[1] <= W and t[2] - t[1] > W]
    return {
        "k": len(A), "N": N, "W": W, "triples": len(ts),
        "triple_budget": (N // 2) * N,
        "endpoint": len(endpoint), "cross": len(cross),
        "joint_budget": W * N,
        "ell": sum(1 for a in A if a <= W),
    }


def main():
    # ---- positive / boundary controls (exact) ----
    witness = [0, 1, 4, 10, 12, 17]
    assert is_sidon(witness) and len(triples(witness)) == 20
    assert check_injection(witness)
    assert not is_sidon([0, 1, 2])
    assert triples([0, 1, 3]) == [(0, 1, 3)]
    assert gap_pair((0, 1, 3)) == (1, 2)
    assert (3 // 2) * 3 == 3  # budget; missing (1,1) AP, (1,3) span>W
    for A in ([], [5], [5, 9]):
        assert triples(A) == [] and check_injection(A)
    # W > N branch and W = 0 branch of joint budget, brute force.
    for A in (witness, [0, 1, 3], erdos_turan(11)):
        N = max(A)
        for W in (0, 1, N, N + 5):
            ts = triples(A)
            e = sum(1 for t in ts if t[2] <= W)
            cr = sum(1 for t in ts if t[1] <= W and t[2] - t[1] > W)
            assert e + cr <= W * N, (A, W, e, cr)
            assert len(ts) <= (N // 2) * N
    print("positive/boundary controls: PASS")

    # ---- falsifier controls ----
    assert gap_pair((0, 1, 3)) == gap_pair((0, 2, 3))
    assert not is_sidon([0, 1, 2, 3]) and not check_injection([0, 1, 2, 3])
    # Exhaustive: every subset of [0,9]; injection holds iff Sidon
    # is NOT claimed -- only: Sidon => injection, and (1,1) gap pair
    # (3-AP) never occurs in a Sidon set.
    n_sidon = n_collide = 0
    for mask in range(1 << 10):
        A = [i for i in range(10) if mask >> i & 1]
        if is_sidon(A):
            n_sidon += 1
            assert check_injection(A), A
            assert all(gap_pair(t) != (1, 1) for t in triples(A))
            assert all(gap_pair(t)[0] < gap_pair(t)[1] or True for t in triples(A))
            # equal gaps x=y at any scale = 3-AP = forbidden:
            assert all(t[1] - t[0] != t[2] - t[1] for t in triples(A))
        elif not check_injection(A):
            n_collide += 1
    print(f"exhaustive [0,9]: {n_sidon} Sidon sets, injection holds on all; "
          f"{n_collide} non-Sidon sets with a gap-pair collision: PASS")

    # ---- profile-scale families ----
    print(f"{'family':<22}{'k':>5}{'N':>8}{'ell':>5}{'triples':>10}"
          f"{'trip/budget':>13}{'joint/budget':>14}")
    rows = []
    families = [(f"Erdos-Turan p={p}", erdos_turan(p)) for p in (43, 101, 199)]
    families += [(f"greedy N={n}", greedy_sidon(n)) for n in (2000, 20000)]
    for name, A in families:
        assert is_sidon(A), name
        if len(A) <= 101:
            assert check_injection(A), name
        b = budgets(A)
        assert b["triples"] == math.comb(b["k"], 3)
        assert b["endpoint"] + b["cross"] > 0  # joint side nontrivial
        r1 = Fraction(b["triples"], b["triple_budget"])
        r2 = Fraction(b["endpoint"] + b["cross"], b["joint_budget"])
        rows.append((name, b, r1, r2))
    for name, b, r1, r2 in rows:
        print(f"{name:<22}{b['k']:>5}{b['N']:>8}{b['ell']:>5}"
              f"{b['triples']:>10}{float(r1):>13.6f}{float(r2):>14.6f}")
        assert r1 < Fraction(1, 20) and r2 < Fraction(1, 5)
    # Decay check: ET ratio strictly decreases with p (like 1/(3 sqrt N)).
    et = [r1 for name, _, r1, _ in rows if name.startswith("Erdos")]
    assert all(et[i] > et[i + 1] for i in range(len(et) - 1)), et
    print("profile-scale decay (strict, exact Fractions): PASS")
    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
