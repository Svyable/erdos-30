#!/usr/bin/env python3
"""Exact controls for the Joint-2 frontier profile-scale kill (erdos-30).

Labels: [exact-computation].  No epsilon / delta / D-gap / coefficient claim.
Guards are explicit raises, so `python3 -O check.py` still checks.

Question (PR #59 flip): on profile-shaped near-extremal Sidon families,
does the frontier-separated ratio  sum_x |F_L(x)| / |I|  approach 1 at
profile scale (window length ell ~ N^{3/4}, aligned x + L ~ N)?
Answer measured here: no.  The ratio is capped by the realised-sum
density |(A+A) cap I| / |I| ~ 1/2 (ordered representations pair up,
repCount / ell ~ 1), and actual separated ratios are ~0.15 because
translates of a sparse cluster also fill only ~1/4 of the window.
At ell = N^{1/4} the max sum density is ~0.93: the kill is
scale-specific, and that regime cannot host a large cluster
(diam L >= |L|(|L|-1)/2 forces |I| up to profile scale).
"""
import bisect
import math
import random
from collections import Counter
from itertools import combinations


def check(cond, msg):
    if not cond:
        raise SystemExit(f"FAIL: {msg}")


def is_sidon(A):
    diffs = [b - a for a, b in combinations(sorted(A), 2)]
    return len(diffs) == len(set(diffs))


# --- Bose-Chowla family: GF(p^2), D = {i : g^i has theta-coefficient 1},
#     |D| = p in Z_{p^2-1}, lifted to [0, p^2-1).  Extremal: k ~ sqrt(N).
def _gf2(p):
    for a in range(p):
        for b in range(p):
            if all((x * x + a * x + b) % p != 0 for x in range(p)):
                return a, b
    raise SystemExit("no irreducible quadratic")


def _mul2(u, v, p, a, b):
    return ((u[0] * v[0] - u[1] * v[1] * b) % p,
            (u[0] * v[1] + u[1] * v[0] - u[1] * v[1] * a) % p)


def bose_chowla(p):
    a, b = _gf2(p)
    n = p * p - 1
    g = None
    for u0 in range(p):
        for u1 in range(p):
            if (u0, u1) == (0, 0):
                continue
            seen, cur, ok = set(), (1, 0), True
            for _ in range(n):
                if cur in seen:
                    ok = False
                    break
                seen.add(cur)
                cur = _mul2(cur, (u0, u1), p, a, b)
            if ok and cur == (1, 0):
                g = (u0, u1)
                break
        if g is not None:
            break
    check(g is not None, f"bose p={p}: no primitive element")
    D, cur = [], (1, 0)
    for i in range(n):
        if cur[1] == 1:
            D.append(i)
        cur = _mul2(cur, g, p, a, b)
    return sorted(D), n


def erdos_turan(p):
    return sorted(2 * p * i + (i * i) % p for i in range(p))


def two_block_ruler(p):
    k = (p - 1) // 2
    C = 5 * p * p
    left = [2 * p * ((i * i) % p) + i for i in range(1, k + 1)]
    right = [C + 2 * p * ((i * i) % p) - i for i in range(1, k + 1)]
    return sorted(left + right)


def max_window(A, ell):
    """Max over length-ell windows of realised-sum count and repCount."""
    sums = sorted({x + y for x in A for y in A})
    reps = Counter(x + y for x in A for y in A)
    items = sorted(reps.items())
    keys = [s for s, _ in items]
    pref = [0]
    for _, v in items:
        pref.append(pref[-1] + v)
    cand = sorted({s for s in sums} | {s - ell + 1 for s in sums})
    best_s = max(bisect.bisect_left(sums, t + ell) - bisect.bisect_left(sums, t)
                 for t in cand)
    best_r = max(pref[bisect.bisect_left(keys, t + ell)]
                 - pref[bisect.bisect_left(keys, t)] for t in cand)
    return best_s, best_r


def separated_ratio(A, L, holes):
    """Greedy max-weight separated hole set (weight = frontier size),
    deterministic order + seeded restarts.  Returns diagnostics and
    verifies the Lean kill inequality numerically on the window."""
    S = {x + y for x in A for y in A}
    reps = Counter(x + y for x in A for y in A)
    w = {x: sum(1 for l in L if x + l in S) for x in holes}
    lag = [l2 - l1 for l1 in L for l2 in L if l2 != l1]
    rng = random.Random(20261212)
    orders = [sorted(holes, key=lambda x: (-w[x], x))]
    for _ in range(20):
        o = holes[:]
        rng.shuffle(o)
        orders.append(o)
    best = None
    for o in orders:
        H, blocked = [], set()
        for x in o:
            if x not in blocked:
                H.append(x)
                blocked.add(x)
                for d in lag:
                    blocked.add(x + d)
        tot = sum(w[x] for x in H)
        if best is None or tot > best[0]:
            best = (tot, H)
    tot, H = best
    # separation verified exactly
    check(all(x + l != y + l2 for x, y in combinations(H, 2)
              for l in L for l2 in L), "separated set not separated")
    lo = min(holes) + min(L)
    hi = max(holes) + max(L)
    ilen = hi - lo + 1
    rep = sum(reps.get(s, 0) for s in range(lo, hi + 1))
    excess = max(0, rep - ilen)
    # Lean: 2*tot <= |I| + E + |A| under repCount <= |I| + E
    check(2 * tot <= ilen + excess + len(A), "kill inequality violated")
    # cluster diameter tradeoff: distinct positive differences
    m = len(L)
    check(max(L) - min(L) >= m * (m - 1) // 2, "diam tradeoff violated")
    return {
        "tot": tot, "ratio": tot / ilen, "H": len(H),
        "fill": len(H) * m / ilen,
        "avgfront": (sum(w.values()) / len(holes) / m) if holes else 0.0,
        "ilen": ilen, "rep_ratio": rep / ilen,
    }


def main():
    # --- small-scale saturation: hypothesis essential [boundary/falsifier]
    A0, L0, H0, I0 = [0, 2, 3], [2, 3], [1], [3, 4]
    check(is_sidon(A0), "saturation A not Sidon")
    S0 = {x + y for x in A0 for y in A0}
    tot0 = sum(1 for x in H0 for l in L0 if x + l in S0)
    rep0 = sum(1 for a in A0 for b in A0 if a + b in I0)
    check((tot0, len(I0), rep0) == (2, 2, 3),
          f"saturation control {(tot0, len(I0), rep0)} != (2,2,3)")
    print("boundary saturation: ratio 1 at small scale, repCount 3 > |I| 2 "
          "(profile hypothesis essential)")

    # --- profile families at ell = N^{3/4}: density/rep ceilings
    families = []
    for p in (43, 101, 199):
        A, n = bose_chowla(p)
        families.append((f"bose-chowla p={p}", A, n, 0.56, 1.10))
    # endpoint-shifted Bose: cyclic shift maximising endpoint count
    A, n = bose_chowla(101)
    ell = int(round(n ** 0.75))
    best = max((sum(1 for x in A if (x + s) % n < ell or (x + s) % n >= n - ell), s)
               for s in range(n))
    cnt, shift = best
    uniform = 2 * ell * len(A) / n
    check(cnt > uniform + 8, f"endpoint shift excess too small {cnt} vs {uniform:.1f}")
    B = sorted((x + shift) % n for x in A)
    print(f"endpoint-shifted bose p=101: endpoint count {cnt} vs uniform "
          f"{uniform:.1f} (excess {cnt - uniform:.1f} ~ {((cnt-uniform)/n**0.25):.2f} N^1/4)")
    families.append(("bose-shifted-endpoint p=101", B, n, 0.56, 1.10))
    for p in (101, 199):
        A = erdos_turan(p)
        families.append((f"erdos-turan p={p}", A, max(A), 0.30, 0.55))
    A = two_block_ruler(101)
    families.append(("two-block-ruler p=101", A, max(A), 0.20, 0.40))

    for name, A, n, dens_cap, rep_cap in families:
        check(is_sidon(A), f"{name}: not Sidon")
        ell = int(round(n ** 0.75))
        bs, br = max_window(A, ell)
        print(f"{name}: k={len(A)} N={n} k/sqrtN={len(A)/math.sqrt(n):.3f} "
              f"ell=N^3/4={ell} maxsumdens={bs/ell:.3f} maxrep/ell={br/ell:.3f}")
        check(bs / ell < dens_cap, f"{name}: sum density {bs/ell:.3f} >= {dens_cap}")
        check(br / ell < rep_cap, f"{name}: rep ratio {br/ell:.3f} >= {rep_cap}")

    # --- scale boundary positive control: ell = N^{1/4} density near 1
    A, n = bose_chowla(199)
    ell = int(round(n ** 0.25))
    bs, br = max_window(A, ell)
    print(f"scale boundary bose p=199 ell=N^1/4={ell}: "
          f"maxsumdens={bs/ell:.3f} maxrep/ell={br/ell:.3f} (kill is scale-specific)")
    check(bs / ell > 0.85, "scale-boundary density should exceed 0.85")

    # --- aligned separated ratio: x + L ~ N (sum-density peak)
    for p in (101, 199):
        A, n = bose_chowla(p)
        Aset = set(A)
        W = int(round(n ** 0.75))
        configs = [
            ("Lleft+Hright", [a for a in A if a < W],
             [x for x in range(n - W, n) if x not in Aset]),
            ("Lmid+Hmid", [a for a in A if abs(a - n // 2) < W // 2],
             [x for x in range(n // 2 - W // 2, n // 2 + W // 2) if x not in Aset]),
            ("Lleft+Hmid", [a for a in A if a < W],
             [x for x in range(n // 2 - W // 2, n // 2 + W // 2) if x not in Aset]),
        ]
        for cname, L, holes in configs:
            check(L and holes, f"p={p} {cname}: empty config")
            d = separated_ratio(A, L, holes)
            print(f"bose p={p} {cname}: |L|={len(L)} |H|={d['H']} "
                  f"fill={d['fill']:.3f} avgfront/|L|={d['avgfront']:.3f} "
                  f"sepRatio={d['ratio']:.3f} rep/|I|={d['rep_ratio']:.3f}")
            check(d["ratio"] < 0.25, f"p={p} {cname}: ratio {d['ratio']:.3f} >= 0.25")
            check(d["fill"] < 0.40, f"p={p} {cname}: fill {d['fill']:.3f} >= 0.40")
            if "Hmid" not in cname or "Lmid" in cname:
                # aligned: frontier per hole near half the cluster
                check(0.40 < d["avgfront"] < 0.55,
                      f"p={p} {cname}: avgfront {d['avgfront']:.3f} outside (0.40,0.55)")

    print("ALL CHECKS PASS")


if __name__ == "__main__":
    main()
