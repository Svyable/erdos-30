#!/usr/bin/env python3
"""Exact regression controls for the repaired Sidon definition and joint cuts.

This is finite verification, not a proof of a uniform asymptotic defect.
The sum test uses unordered pairs with repetition; the difference test uses
all ordered nonzero pairs. Failures remain active under python -O.
"""
from itertools import combinations, combinations_with_replacement, product


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def subsets(items):
    items = tuple(items)
    for mask in range(1 << len(items)):
        yield tuple(x for i, x in enumerate(items) if mask >> i & 1)


def sum_sidon(a):
    values = [x + y for x, y in combinations_with_replacement(a, 2)]
    return len(values) == len(set(values))


def difference_sidon(a):
    values = [x - y for x, y in product(a, repeat=2) if x != y]
    return len(values) == len(set(values))


def old_sidon(a):
    owners = {}
    for x, y in product(a, repeat=2):
        for u, v in owners.get(x - y, ()):
            if not ((x == u and y == v) or (x == v and y == u)):
                return False
        owners.setdefault(x - y, []).append((x, y))
    return True


def counts(s):
    return tuple(sum(x % 2 == r for x in s) for r in (0, 1))


def capacity(d, s):
    return sum(min(x, y) for x, y in zip(counts(d), counts(s)))


def mismatch(d, s):
    return sum(abs(x - y) for x, y in zip(counts(d), counts(s)))


sets_checked = sidon_sets = families_checked = windows_checked = 0
for a in subsets(range(-4, 5)):
    sets_checked += 1
    sums = sum_sidon(a)
    require(sums == difference_sidon(a), ("definition bridge", a))
    require(old_sidon(a) == (len(a) <= 1), ("old predicate", a))
    if not sums:
        continue
    sidon_sets += 1
    pairs = tuple(combinations(a, 2))
    for p in subsets(pairs):
        families_checked += 1
        d0 = {y - x for x, y in p}
        s0 = {x + y for x, y in p}
        require(len(d0) == len(p) == len(s0), ("joint injectivity", a, p))
        for d, s in ((d0, s0), (d0 | {-7, 8}, s0),
                     (d0, s0 | {-9, 10}), (d0 | {-7, 8}, s0 | {-9, 10})):
            windows_checked += 1
            cap, defect = capacity(d, s), mismatch(d, s)
            require(len(p) <= cap, ("parity bound", a, p, d, s))
            require(2 * cap + defect == len(d) + len(s),
                    ("capacity balance", d, s))
            require(2 * len(p) + defect <= len(d) + len(s),
                    ("defect transfer", a, p, d, s))
            diagonal = {2 * x for x in a}
            available = s - diagonal
            require(not s0 & diagonal, ("diagonal exclusion", a, p))
            require(len(p) <= capacity(d, available),
                    ("diagonal capacity", a, p, d, s))
            require(2 * len(p) + mismatch(d, available) + len(s & diagonal)
                    <= len(d) + len(s), ("diagonal defect transfer", a, p, d, s))

require(sum_sidon((0, 1, 4, 6)), "four-point positive control")
require(not sum_sidon((0, 1, 4, 5)), "one-point perturbation control")
require(not old_sidon((0, 1)), "zero-difference falsifier")
require(capacity({1, 3}, {2, 4}) == 0 and min(2, 2) == 2,
        "strict joint-cut control")
a, p = (0, 1, 3), ((0, 1), (1, 3))
d, s = {y - x for x, y in p}, {x + y for x, y in p}
require(sum_sidon(a) and len(p) == capacity(d, s) == 2,
        "balanced actual owner family saturates: no universal positive loss")
require(capacity(set(), set()) == 0, "empty boundary")
a, p = (0, 1, 3), ((0, 1), (0, 3), (1, 3))
d, s = {1, 2, 3, 4}, {0, 1, 2, 3, 4, 6}
require(sum_sidon(a) and capacity(d, s) == 4
        and capacity(d, s - {2*x for x in a}) == len(p) == 3,
        "strict diagonal improvement on actual Sidon owners")
print(f"PASS: {sets_checked} sets, {sidon_sets} Sidon sets, "
      f"{families_checked} pair families, {windows_checked} windows.")
print("Positive, zero-difference falsifier, one-point perturbation, "
      "strict-cut, empty boundary, and balanced saturation controls passed.")
print("Uniform near-extremal mismatch remains UNPROVED.")
