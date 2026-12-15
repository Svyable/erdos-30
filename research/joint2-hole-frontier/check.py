#!/usr/bin/env python3
"""Exact controls for the hole sum-frontier budget (Joint 2, erdos-30).

Labels: [exact-computation].  No epsilon / D-gap / coefficient claim.
Guards are explicit raises, so `python3 -O check.py` still checks.
"""
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def is_sidon(A):
    diffs = [b - a for a, b in combinations(sorted(A), 2)]
    return len(diffs) == len(set(diffs))


SUMS = {}
def frontier(A, L, x):
    key = tuple(A)
    if key not in SUMS:
        SUMS[key] = {a + b for a in A for b in A}
    return {x + l for l in L} & SUMS[key]


def budget_check(A, L, H, label):
    check(is_sidon(A), f"{label}: A not Sidon")
    check(set(L) <= set(A), f"{label}: L not subset of A")
    total = sum(len(frontier(A, L, x)) for x in H)
    sums = {a + b for a in A for b in A}
    rhs = len(sums) + len(H) * (len(H) - 1) // 2
    check(total <= rhs, f"{label}: budget violated {total} > {rhs}")
    # pairwise sharing cap
    for x, y in combinations(H, 2):
        shared = frontier(A, L, x) & frontier(A, L, y)
        check(len(shared) <= 1, f"{label}: sharing {len(shared)} at {x},{y}")
    return total, rhs


def separated(L, H):
    return all(x + l != y + l2 for x, y in combinations(H, 2)
               for l in L for l2 in L)


def greedy_sidon(n):
    A, diffs = [], set()
    x = 0
    while len(A) < n:
        new = {x - a for a in A}
        if not (new & diffs) and len(new) == len(A):
            A.append(x)
            diffs |= new
        x += 1
    return A


def bose(p):
    # Erdos-Turan construction a_i = 2 p i + (i^2 mod p); verified Sidon below.
    return sorted(2 * p * i + (i * i) % p for i in range(p))


def main():
    # --- positive controls ---
    A1 = [0, 1, 4, 10, 12, 17]   # homometric pair, identical lag multisets
    A2 = [0, 1, 8, 11, 13, 17]
    lags = lambda A: sorted(b - a for a, b in combinations(A, 2))
    check(lags(A1) == lags(A2), "homometric lag multisets differ")
    L = [0, 1]
    H = [2, 3, 5, 6, 7, 9, 14, 15]
    t1, _ = budget_check(A1, L, H, "homometric-1")
    t2, _ = budget_check(A2, L, H, "homometric-2")
    print(f"homometric frontier totals (same lags, location differs): {t1} vs {t2}")
    check(t1 != t2, "frontier total is lag-determined on homometric control")

    # boundary saturation A=H=L={0,1,4}: 9 = 6 + 3
    total, rhs = budget_check([0, 1, 4], [0, 1, 4], [0, 1, 4], "saturation")
    check((total, rhs) == (9, 9), f"saturation control {(total, rhs)} != (9,9)")
    print("boundary saturation: 9 = 6 + 3 (pair term necessary)")

    # empty / singleton boundaries
    check(budget_check(A1, [], H, "empty-L")[0] == 0, "empty L frontier nonzero")
    check(budget_check(A1, L, [], "empty-H")[0] == 0, "empty H total nonzero")
    check(len(frontier(A1, A1, 4)) == len(A1), "point of A must have full frontier")

    # --- falsifier controls ---
    check(not is_sidon([0, 1, 2]), "{0,1,2} wrongly Sidon")
    shared = frontier([0, 1, 2], [0, 1, 2], 0) & frontier([0, 1, 2], [0, 1, 2], 1)
    check(len(shared) == 2, f"non-Sidon sharing control: {len(shared)} != 2")
    print("falsifier: non-Sidon {0,1,2} holes 0,1 share 2 frontier points")

    # frontier-separated => disjoint frontiers, no pair term
    check(separated([0, 1, 4], [20, 30, 45]), "separated example not separated")
    check(not separated([0, 1, 4], [20, 21]), "non-separated example passed")
    for A, Lx, Hx in [(A1, [0, 1, 4], [20, 30, 45]), (bose(13), bose(13)[:4], [500, 700, 900])]:
        if separated(Lx, Hx):
            tot = sum(len(frontier(A, Lx, x)) for x in Hx)
            union = set().union(*(frontier(A, Lx, x) for x in Hx)) if Hx else set()
            check(tot == len(union), "separated frontiers not disjoint")

    # --- near-extremal diagnostics (exact computation, no claim) ---
    for label, A in [("greedy-25", greedy_sidon(25)), ("bose-31", bose(31)),
                     ("bose-43", bose(43))]:
        check(is_sidon(A), f"{label} not Sidon")
        N = max(A)
        k = len(A)
        Lx = [a for a in A if a <= N // 8] or A[:2]
        Rx = [a for a in A if a >= 7 * N // 8] or A[-2:]
        holes = [x for x in range(N // 4, 3 * N // 4) if x not in set(A)]
        # localised window for holes x Lx
        lo = min(holes) + min(Lx); hi = max(holes) + max(Lx)
        total, rhs = budget_check(A, Lx, holes[::37], label)  # sampled holes, sharing check
        full = sum(len(frontier(A, Lx, x)) for x in holes)
        loc_rhs = (hi - lo + 1) + len(holes) * (len(holes) - 1) // 2
        # greedy maximal frontier-separated subset of holes over Lx
        lagL = {l2 - l1 for l1 in Lx for l2 in Lx}
        sep_holes = []
        for x in holes:
            if all(x - y not in lagL for y in sep_holes):
                sep_holes.append(x)
        check(separated(Lx, sep_holes), f"{label}: greedy separated set not separated")
        sep_total = sum(len(frontier(A, Lx, x)) for x in sep_holes)
        print(f"{label}: k={k} N={N} |L|={len(Lx)} |R|={len(Rx)} holes={len(holes)} "
              f"frontier/hole={full/len(holes):.2f} (max {len(Lx)}) "
              f"localised ratio={full/loc_rhs:.4f} "
              f"separated holes={len(sep_holes)} sep frontier={sep_total} "
              f"window={hi-lo+1} sep ratio={sep_total/(hi-lo+1):.4f}")

    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
