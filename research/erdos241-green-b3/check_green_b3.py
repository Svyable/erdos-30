#!/usr/bin/env python3
"""Exact brute-force checker for the Green B3 combinatorial core.

Verifies, for every subset A of {1..8} that is B3 (triple sums distinct
up to permutation), the exact integer statements proved in
GreenB3Core.lean:

  * tripleCount:  #{a+b-c=x}     <= 2 (1 + |A| * 1_A(x))       for all x
  * Lemma 16:     #{a+b-c-d=x}   <= 2|A| (1 + #{a-c=x})        for all x
  * counting:     |A|^3          <= 18 N                        (A subset [1,N])
  * energy:       sum_x r_{A-A}(x)^2 = #{a+b=c+d}
                  = sum_s r_{A+A}(s)^2
  * triple sums:  #{a+b+c=s}     <= 6                          for all s

Controls (all must hold; explicit raises, so `python3 -O` cannot
disable them):
  * positive: known B3 sets pass every check;
  * falsifier: named non-B3 sets violate the triple/Lemma-16 bounds,
    so the checker can actually fail;
  * boundary: empty set, singleton, N=0/1 counting cases.
"""
import itertools
import sys


def require(cond, msg):
    if not cond:
        raise SystemExit(f"CHECK FAILED: {msg}")


def is_b3(A):
    seen = {}
    for t in itertools.combinations_with_replacement(sorted(A), 3):
        s = sum(t)
        if s in seen:
            return False
        seen[s] = t
    return True


def triple_count(A, x):
    return sum(1 for a in A for b in A for c in A if a + b - c == x)


def quad_count(A, x):
    return sum(1 for a in A for b in A for c in A for d in A
               if a + b - c - d == x)


def diff_count(A, x):
    return sum(1 for a in A for c in A if a - c == x)


def pair_sum_count(A, s):
    return sum(1 for a in A for b in A if a + b == s)


def triple_sum_count(A, s):
    return sum(1 for a in A for b in A for c in A if a + b + c == s)


def energy(A):
    return sum(1 for a in A for b in A for c in A for d in A if a + b == c + d)


def check_b3_set(A, N):
    """All Lean-statement checks for one B3 set A subset [1,N]."""
    m = len(A)
    span = range(-2 * N - 2, 3 * N + 3)
    for x in span:
        require(triple_count(A, x) <= 2 * (1 + m * (1 if x in A else 0)),
                f"tripleCount bound A={A} x={x}")
        require(quad_count(A, x) <= 2 * m * (1 + diff_count(A, x)),
                f"Lemma16 bound A={A} x={x}")
        require(triple_sum_count(A, x) <= 6,
                f"tripleSumCount<=6 A={A} s={x}")
    require(m ** 3 <= 18 * N, f"counting bound A={A} N={N}")
    e = energy(A)
    require(sum(diff_count(A, x) ** 2 for x in span) == e,
            f"diff energy identity A={A}")
    require(sum(pair_sum_count(A, s) ** 2 for s in span) == e,
            f"sum energy identity A={A}")


def main():
    # Positive controls: genuine B3 sets (incl. powers of 4, and a
    # Bose-Chowla-flavoured example verified by is_b3 itself).
    positives = [[], [1], [1, 2], [1, 4, 16, 64], [0, 1, 4, 13, 32]]
    # Note: [0,...] is shifted into [1,N] for the counting check.
    for A in positives:
        require(is_b3(A), f"positive control not B3: {A}")
        B = [a + 1 for a in A]
        check_b3_set(B, max(B) if B else 0)

    # Boundary controls.
    check_b3_set([], 0)
    check_b3_set([1], 1)
    require(0 ** 3 <= 18 * 0 and 1 ** 3 <= 18 * 1, "boundary counting")

    # Falsifier controls: non-B3 sets where the bounds genuinely fail,
    # proving the checks above are not vacuous.
    falsifiers = [list(range(1, 6)), list(range(1, 11))]
    for A in falsifiers:
        require(not is_b3(A), f"falsifier unexpectedly B3: {A}")
        m = len(A)
        triple_excess = max(
            triple_count(A, x) - 2 * (1 + m * (1 if x in A else 0))
            for x in range(-20, 31))
        quad_excess = max(
            quad_count(A, x) - 2 * m * (1 + diff_count(A, x))
            for x in range(-20, 31))
        require(triple_excess > 0,
                f"falsifier {A} does not violate triple bound")
        require(quad_excess > 0,
                f"falsifier {A} does not violate Lemma 16 bound")

    # Exhaustive: every B3 subset of {1..8}.
    n_b3 = 0
    for mask in range(1 << 8):
        A = [i + 1 for i in range(8) if mask >> i & 1]
        if is_b3(A):
            n_b3 += 1
            check_b3_set(A, 8)
    require(n_b3 > 0, "no B3 subsets found (checker broken)")
    print(f"OK: {n_b3} B3 subsets of [1,8] pass all checks; "
          f"{len(positives)} positive, {len(falsifiers)} falsifier, "
          f"boundary controls pass")
    return 0


if __name__ == "__main__":
    sys.exit(main())
