#!/usr/bin/env python3
"""Exact replay for the two-block quadratic-ruler endpoint counterexample.

Construction (p odd prime, k = (p-1)/2, r_i = i^2 mod p, 1 <= i <= k):
  left block   L_i  = 2 p r_i + i
  right block  R_i  = C + 2 p r_i - i        (reflected low digit, rebased)
with C = 5 p^2.  L union (R - C) is the signed quadratic ruler
x(t) = 2 p (t^2 mod p) + t, t in [-k, k] \\ {0}, which is Sidon
(pair sums determine the unordered pair; see the Lean core).
Translating the right block by C > 2 * max(L union (R-C)) preserves
the Sidon property (also in the Lean core).

Endpoint (index-paired mirror) matching:
  E = sum_i | (L_i - min L) - (max R - R_i) |          = Theta(k^3)
Sorted (rearrangement) matching:
  M = sum_j | L_(j) - min L - (max R - R)_(j) |        = O(k^(5/2) log k)
where (j) denotes sorted order.  M <= E always (rearrangement);
the point is that E cannot be bounded by M up to the sorted error.

All arithmetic below is exact integer arithmetic.  Sidon is checked
by brute-force pair sums for small primes; at p = 8191 (k = 4095)
the matching quantities are computed exactly and the Sidon property
is the proved statement, not a 33-million-pair brute force
(pass --full to brute-force it anyway with a hash set).
"""
import argparse
import sys


def blocks(p):
    k = (p - 1) // 2
    r = [(i * i) % p for i in range(k + 1)]
    L = [2 * p * r[i] + i for i in range(1, k + 1)]
    R0 = [2 * p * r[i] - i for i in range(1, k + 1)]
    C = 5 * p * p
    R = [C + x for x in R0]
    return k, r, L, R0, R


def is_sidon_bruteforce(S):
    seen = set()
    S = sorted(S)
    for i, a in enumerate(S):
        for b in S[i:]:
            s = a + b
            if s in seen:
                return False
            seen.add(s)
    return True


def matching(p):
    k, r, L, R0, R = blocks(p)
    minL, maxR = min(L), max(R)
    E = sum(abs((L[i] - minL) - (maxR - R[i])) for i in range(k))
    left_sorted = sorted(x - minL for x in L)
    right_mirror_sorted = sorted(maxR - x for x in R)
    M = sum(abs(a - b) for a, b in zip(left_sorted, right_mirror_sorted))
    return k, L, R0, R, E, M


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--full", action="store_true",
                    help="brute-force Sidon at p=8191 as well (slow)")
    args = ap.parse_args()

    # 1. Brute-force Sidon + separation hypotheses for small primes.
    for p in [7, 11, 13, 101, 1009]:
        k, r, L, R0, R = blocks(p)
        assert len(set(L)) == k and len(set(R0)) == k
        assert not (set(L) & set(R0)), "blocks must be disjoint"
        assert is_sidon_bruteforce(L + R0), f"signed ruler not Sidon at p={p}"
        assert is_sidon_bruteforce(L + R), f"separated union not Sidon at p={p}"
        # Separation hypothesis used in the Lean lemma: C > 2M.
        assert 5 * p * p > 2 * max(max(L), max(R0))
        kk, _, _, _, E, M = matching(p)
        print(f"p={p:5d} k={kk:5d} Sidon OK  E/k^3={E / kk**3:.6f}  "
              f"M/k^(5/2)={M / kk**2.5:.6f}  M/E={100 * M / E:.4f}%")

    # 2. Exact replay at k = 4095, p = 8191.
    p = 8191
    k, L, R0, R, E, M = matching(p)
    assert k == 4095
    residues = sorted((i * i) % p for i in range(1, k + 1))
    assert len(set(residues)) == k
    print(f"\np={p} k={k}")
    print(f"  min L = {min(L)}, max L = {max(L)}, diam L = {max(L) - min(L)}")
    print(f"  endpoint index matching  E = {E}")
    print(f"    E / k^3 = {E / k**3:.10f}")
    print(f"  sorted mirror matching   M = {M}")
    print(f"    M / k^3 = {M / k**3:.10f}   ({100 * M / k**3:.4f}% of k^3)")
    print(f"    M / k^(5/2) = {M / k**2.5:.10f}")
    print(f"    M / E = {100 * M / E:.4f}%")
    # Sorted matching of the left block against its endpoint arithmetic
    # progression, for comparison with the quoted 4.90% figure.
    diam = max(L) - min(L)
    left_sorted = sorted(x - min(L) for x in L)
    # exact rational AP displacement, scaled by (k-1) to stay integral
    ap_num = sum(abs(left_sorted[j] * (k - 1) - diam * j) for j in range(k))
    print(f"  sorted L vs endpoint AP  = {ap_num / (k - 1):.4f}  "
          f"({100 * ap_num / (k - 1) / k**3:.4f}% of k^3)")
    if args.full:
        ok = is_sidon_bruteforce(L + R)
        print(f"  brute-force Sidon at p=8191: {ok}")
        assert ok
    print("\nAll exact checks passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
