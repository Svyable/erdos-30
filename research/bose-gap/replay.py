#!/usr/bin/env python3
"""Independent finite replay of cyclic-gap compression.

Exhausts every modular Sidon subset of Z/mZ for m=1,...,12.
Checks the forbidden-rotation witness, no-loss unwrapping, and distinct
cyclic gaps. This is falsification only; Lean is the proof checker.
"""
from itertools import combinations


def sidon(values, modulus=None):
    sums = [a + b for i, a in enumerate(values) for b in values[i:]]
    if modulus is not None:
        sums = [s % modulus for s in sums]
    return len(sums) == len(set(sums))


def test():
    total = 0
    example = None
    for m in range(1, 13):
        for mask in range(1 << m):
            a = tuple(i for i in range(m) if mask & (1 << i))
            if not sidon(a, m):
                continue
            k = len(a)
            assert k * max(k - 1, 0) < m, (m, a, "capacity")
            witnesses = [
                u for u in range(m)
                if all((v + u) % m >= k - 1 for v in a)
            ]
            assert witnesses, (m, a, "empty arc")
            u = witnesses[0]
            b = tuple(sorted((v + u) % m - (k - 1) + 1 for v in a))
            assert len(b) == k == len(set(b))
            assert all(1 <= v <= m - k + 1 for v in b)
            assert sidon(b), (m, a, b, "integer Sidon")
            if k >= 2:
                gaps = tuple((a[(i + 1) % k] - a[i]) % m for i in range(k))
                assert all(0 < g < m for g in gaps)
                assert len(gaps) == len(set(gaps)), (m, a, gaps)
                assert sum(gaps) == m
            if example is None and k >= 3:
                example = (m, a, b)
            total += 1
    # A Sidon subset of integers need not be modular Sidon.
    a = (0, 1, 3)
    assert sidon(a) and not sidon(a, 5)
    print("PASS: modular Sidon cyclic compression and gap distinctness")
    print("exhaustive modular Sidon sets:", total)
    print("first nontrivial witness:", example)
    print("falsifier: {0,1,3} integer Sidon, not Sidon mod 5")


if __name__ == "__main__":
    test()
