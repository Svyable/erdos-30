"""Exact checker for the assembled Sidon mechanism (Mechanism.lean).

Controls (all exact integer arithmetic; -O safe: explicit raises,
no bare assert):
  POSITIVE  every Sidon subset of [0,11] (exhaustive), deterministic
            L/R/M/S/W grid: middle identity, spent = e_L+e_R,
            |unspent| = q+slack, J_mid <= B_strip <= B, slack split
            B = J_mid+unseen+locgap, J = pairCount <= |S|*W,
            weighted budget, occupancy cap, cluster floor <= B,
            q <= J_mid <= |S|*q when anchors see every middle pair.
  FALSIFIER non-Sidon sets must produce violations (the checker can
            fail); a mutated budget (B-1) must be detected; demand
            at/below cluster floor must not exceed B.
  BOUNDARY  W=0, empty anchors, empty middle, equality case
            A={0,1} (slack 0), homometric witness J 3 != 2.
Evidence only: no epsilon/delta/coefficient claimed.  See
MECHANISM.md.  Lean: Mechanism.lean.
"""
import sys
from itertools import combinations
from fractions import Fraction


def require(cond, msg):
    if not cond:
        raise SystemExit("FAIL: " + msg)


def is_sidon(A):
    ds = [y - x for x, y in combinations(sorted(A), 2)]
    return len(ds) == len(set(ds))


def pos_diffs(S):
    return {y - x for x, y in combinations(sorted(S), 2)}


def short_diffs(S, W):
    return {d for d in pos_diffs(S) if d <= W}


def pairs(A):
    return [(x, y) for x, y in combinations(sorted(A), 2)]


def short_pairs(A, W):
    return [(x, y) for x, y in pairs(A) if y - x <= W]


def middle_pairs(A, M, W):
    return [(x, y) for x, y in short_pairs(A, W) if x in M or y in M]


def mu(S, W, x, y):
    return sum(1 for s in S if s <= x and y <= s + W)


def max_mult(S, W, d):
    # brute force over all locations, independent of the Lean def
    if not S:
        return 0
    # mu(x,x+d) counts S in [x+d-W, x]; sliding right until the right
    # endpoint hits a point of S does not decrease the count, so
    # x in S attains the max (checked against brute force in tests
    # of the predecessor scripts; here S is the candidate set).
    return max(mu(S, W, x, x + d) for x in S)


def strip_max_mult(S, W, lo, hi, d):
    cand = {lo, hi} | {x for x in S if lo <= x <= hi}
    return max([mu(S, W, x, x + d) for x in cand if lo <= x <= hi]
               or [0])


def mechanism(A, L, R, M, S, W, w=None):
    """Return dict of exact quantities + list of violated claims."""
    A, L, R, M, S = set(A), set(L), set(R), set(M), set(S)
    if w is None:
        w = lambda s: 1 + (s % 3)
    eL, eR = len(short_diffs(L, W)), len(short_diffs(R, W))
    mp = middle_pairs(A, M, W)
    q = len(mp)
    mdiffs = {y - x for x, y in mp}
    slack = len(set(range(1, W + 1)) - short_diffs(L, W)
                - short_diffs(R, W) - mdiffs)
    spent = (pos_diffs(L) | pos_diffs(R)) & set(range(1, W + 1))
    unspent = set(range(1, W + 1)) - spent
    Md = {d: max_mult(S, W, d) for d in range(1, W + 1)}
    B = sum(Md[d] for d in unspent)
    Jmid = sum(mu(S, W, x, y) for x, y in mp)
    unseen = sum(Md[d] for d in unspent - mdiffs)
    locgap = sum(Md[y - x] - mu(S, W, x, y) for x, y in mp)
    J = sum(len([a for a in A if s <= a <= s + W]) *
            (len([a for a in A if s <= a <= s + W]) - 1) // 2 for s in S)
    pair_count = sum(mu(S, W, x, y) for x, y in short_pairs(A, W))
    lo = min([x for x, _ in mp], default=0)
    hi = max([x for x, _ in mp], default=-1)
    Bstrip = sum(strip_max_mult(S, W, lo, hi, d) for d in unspent)
    Jw = sum(sum(w(s) for s in S if s <= x and y <= s + W) for x, y in mp)
    Bw = 0
    for d in unspent:
        best = 0
        cand = S  # same sliding argument, weights nonnegative
        for x in cand:
            best = max(best, sum(w(s) for s in S
                                 if s <= x and x + d <= s + W))
        Bw += best
    occ_lhs = sum(Md[d] * (Md[d] - 1) // 2 for d in unspent)
    occ_rhs = sum(W - d for d in unspent)
    vals = dict(eL=eL, eR=eR, q=q, slack=slack, spent=len(spent),
                unspent=len(unspent), B=B, Jmid=Jmid, unseen=unseen,
                locgap=locgap, J=J, pair_count=pair_count,
                Bstrip=Bstrip, Jw=Jw, Bw=Bw,
                occ_lhs=occ_lhs, occ_rhs=occ_rhs)
    bad = []
    if eL + eR + q + slack != W:
        bad.append("middle identity")
    if len(spent) != eL + eR:
        bad.append("spent = eL+eR")
    if len(unspent) != q + slack:
        bad.append("|unspent| = q+slack")
    if not Jmid <= Bstrip <= B:
        bad.append("Jmid <= Bstrip <= B")
    if B != Jmid + unseen + locgap:
        bad.append("slack split")
    if J != pair_count or J > len(S) * W:
        bad.append("J identity/budget")
    if Jw > Bw:
        bad.append("weighted budget")
    if S <= A and occ_lhs > occ_rhs:
        bad.append("occupancy cap")
    if mp and all(mu(S, W, x, y) >= 1 for x, y in mp) and q > Jmid:
        bad.append("q <= Jmid")
    if Jmid > len(S) * q:
        bad.append("Jmid <= |S| q")
    # cluster floor for C = L (anchors superset checked by caller use)
    if L and L <= S:
        diam = max(L) - min(L)
        floor = len(L) * len({d for d in range(1, W - diam + 1)
                               if d not in spent})
        vals["floor_L"] = floor
        if floor > B:
            bad.append("cluster floor")
    vals["bad"] = bad
    return vals


def main():
    if not __debug__:
        pass  # explicit require() below; -O must not disable checks
    # candidate-max cross-check vs brute force over all locations
    for S in ({0, 1, 4, 10}, {0, 13}, {-5, 0, 7, 8}):
        for W in (0, 3, 7):
            for d in range(0, W + 2):
                brute = max(mu(S, W, x, x + d)
                            for x in range(min(S) - W - 2, max(S) + 2))
                require(max_mult(S, W, d) == brute,
                        f"max_mult candidate S={S} W={W} d={d}")
    # POSITIVE: exhaustive Sidon subsets of [0,11]
    sidon_sets = []
    for r in range(0, 7):
        for A in combinations(range(12), r):
            if is_sidon(A):
                sidon_sets.append(set(A))
    require(len(sidon_sets) > 400, f"only {len(sidon_sets)} Sidon sets")
    n_checks = 0
    for A in sidon_sets:
        srt = sorted(A)
        k = len(srt)
        L = set(srt[:k // 3])
        R = set(srt[2 * k // 3:])
        M = A - L - R
        for W in (0, 1, 3, 6, 11):
            for S in (set(A), set(L) | {r - W for r in R}, set()):
                v = mechanism(A, L, R, M, S, W)
                require(not v["bad"],
                        f"positive A={srt} W={W} S={sorted(S)} {v['bad']}")
                n_checks += 1
    # POSITIVE: Bose-Chowla-ish / greedy larger spot checks via greedy
    A, used = [], set()
    x = 0
    while len(A) < 40:
        if all((x - a) not in used for a in A):
            used |= {x - a for a in A}
            A.append(x)
        x += 1
    require(is_sidon(A), "greedy not Sidon")
    N = max(A)
    X = int(N ** 0.75) // 2
    L = {a for a in A if a <= X}
    R = {a for a in A if a >= N - X}
    M = set(A) - L - R
    for W in (int(N ** 0.5), int(N ** 0.75)):
        for S in (set(A), set(L) | {r - W for r in R}):
            v = mechanism(A, L, R, M, S, W)
            require(not v["bad"], f"greedy W={W} {v['bad']}")
            n_checks += 1
            print(f"greedy40 W={W} |S|={len(S)} Jmid={v['Jmid']} "
                  f"B={v['B']} q={v['q']} slack={v['slack']} "
                  f"locgap={v['locgap']} unseen={v['unseen']}")

    # FALSIFIER 1: non-Sidon set must violate the mechanism
    badA = {0, 1, 2, 3, 4, 5}
    require(not is_sidon(badA), "falsifier set unexpectedly Sidon")
    v = mechanism(badA, {0, 1}, {4, 5}, {2, 3}, set(badA), 5)
    require(len(v["bad"]) > 0, "checker blind to non-Sidon input")

    # FALSIFIER 2: mutated budget B-1 must be detectable when tight.
    # Equality/boundary case A={0,1}, L={0}, R={}, M={1}, W=1, S={0}:
    v = mechanism({0, 1}, {0}, set(), {1}, {0}, 1)
    require(v["slack"] == 0 and v["q"] == 1 and v["Jmid"] == 1
            and v["B"] == 1 and not v["bad"], f"boundary equality {v}")
    require(v["Jmid"] > v["B"] - 1, "mutated budget B-1 not detected")

    # FALSIFIER 3: demand at/below cluster floor cannot exceed B
    v = mechanism(set(A), L, R, M, set(L) | {r - 20 for r in R}, 20)
    if "floor_L" in v:
        require(v["floor_L"] <= v["B"], "floor exceeds B")

    # BOUNDARY: W=0 / empty anchors / empty middle
    v = mechanism({0, 1, 4}, {0}, {4}, {1}, set(), 0)
    require(v["B"] == 0 and v["Jmid"] == 0 and not v["bad"], f"W=0 {v}")
    v = mechanism({0, 1, 4}, {0}, {4}, set(), {0, 4}, 4)
    require(v["q"] == 0 and v["Jmid"] == 0 and not v["bad"],
            f"empty middle {v}")

    # BOUNDARY: homometric witness, lag-blindness (PR #36)
    exA, exB = {0, 1, 4, 10, 12, 17}, {0, 1, 8, 11, 13, 17}
    require(sorted(y - x for x, y in pairs(exA))
            == sorted(y - x for x, y in pairs(exB)), "lag multisets")
    JA = mechanism(exA, set(), set(), set(), {0, 13}, 4)["J"]
    JB = mechanism(exB, set(), set(), set(), {0, 13}, 4)["J"]
    require((JA, JB) == (3, 2), f"homometric J {(JA, JB)}")

    # Exact rational excess->defect arithmetic control:
    # B + Delta <= D and Jmid <= B  ==>  Delta/W <= (D-Jmid)/W
    for (B, Jm, D, W) in [(10, 7, 13, 4), (0, 0, 5, 5), (9, 9, 9, 3)]:
        Delta = D - B
        require(Fraction(Delta, W) <= Fraction(D - Jm, W),
                "excess arithmetic")
    # falsifier: Delta overstated by 1 must break it at equality
    require(Fraction(4, 4) > Fraction(13 - 10, 4), "excess falsifier")

    print(f"OK sidon_sets={len(sidon_sets)} mechanism_checks={n_checks} "
          f"falsifier_violations={len(mechanism(badA, {0,1}, {4,5}, {2,3}, set(badA), 5)['bad'])}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
