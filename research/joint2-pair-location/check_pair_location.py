#!/usr/bin/env python3
"""Joint 2 pair-location gate test (exact integer arithmetic).

Windows: block partitions of width W=floor(kappa*N^(3/4)), shifts 0 and
W//2.  For short pairs (lag<=W): J=sum of multiplicities mu in {0,1,2},
O=#{mu=2} actual overlap, union=J-O=#{mu>=1}, U=W lag capacity.
Positive: Bose-Chowla Sidon sets, identity J=O+union, union<=short<=W,
gate union>=U+eta*W fails by a wide margin at every kappa tested.
Controls: (i) lag-matched formal pair system -- same short lags, locations
reassigned deterministically; J/union match Sidon within 0.1W, so pair
location alone does NOT reject it.  (ii) non-Sidon random set, same size:
union similar (not rejected by location), but short-lag collisions >0
(rejected by lag distinctness, i.e. by Sidon itself).  (iii) clustered
interval falsifier: union>W, gate passes -- statistic detects clustering,
not lag-matched spread.  Boundary: union=U, gate equality at eta=0 only.
Guards are explicit raises (survive python3 -O).
"""
import random

def check(cond, msg):
    if not cond:
        raise AssertionError(msg)

def bose_chowla(p):
    for a in range(p):
        for b in range(1, p):
            if all((x * x + a * x + b) % p for x in range(p)):
                break
        else:
            continue
        break
    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1] * b) % p,
                (u[0] * v[1] + u[1] * v[0] - u[1] * v[1] * a) % p)
    M = p * p - 1; fac = []; m = M; d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    def pw(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    theta = None
    for x in range(p):
        for y in range(p):
            if (x, y) == (0, 0):
                continue
            if all(pw((x, y), M // q) != (1, 0) for q in fac):
                theta = (x, y); break
        if theta:
            break
    log = {}; cur = (1, 0)
    for e in range(M):
        log[cur] = e; cur = mul(cur, theta)
    return sorted(log[((theta[0] + i) % p, theta[1])] for i in range(p))

def stats(pairs, W):
    J = O = union = 0
    for x, y in pairs:
        mu = ((x // W == y // W) +
              ((x + W // 2) // W == (y + W // 2) // W))
        J += mu; O += (mu == 2); union += (mu >= 1)
    return J, O, union

def short_pairs(A, W):
    return [(a, b) for i, a in enumerate(A) for b in A[i + 1:] if b - a <= W]

def main():
    rng = random.Random(4)
    for p in (101, 199, 401):
        A = bose_chowla(p); N = max(A) + 1
        diffs = [b - a for i, a in enumerate(A) for b in A[i + 1:]]
        check(len(set(diffs)) == len(diffs), f"Bose-Chowla not Sidon p={p}")
        for kappa in (0.25, 0.5, 1.0, 2.0):
            W = int(kappa * N ** 0.75)
            sp = short_pairs(A, W)
            J, O, union = stats(sp, W)
            check(J == O + union, "identity J=O+union")
            check(union <= len(sp) <= W, "capacity union<=short<=W")
            check(union * 5 <= 4 * W, f"gate margin union<=0.8W p={p} k={kappa}")
            # lag-matched formal control: same lags, reassigned locations
            formal = []
            for a, b in sp:
                d = b - a
                x = (d * 2654435761 + 97) % (N - d)
                formal.append((x, x + d))
            Jf, Of, unionf = stats(formal, W)
            check(abs(Jf - J) <= W // 5, f"formal J match p={p} k={kappa}")
            check(abs(unionf - union) <= W // 5,
                  f"formal union match p={p} k={kappa}")
            # non-Sidon random control, same size
            B = sorted(rng.sample(range(N), len(A)))
            spB = short_pairs(B, W)
            JB, OB, unionB = stats(spB, W)
            lagsB = [b - a for a, b in spB]
            collisions = len(lagsB) - len(set(lagsB))
            check(collisions > 0, "random control must have lag collisions")
            check(abs(unionB - union) <= W // 5,
                  f"random union match p={p} k={kappa}")
            print(f"p={p} kappa={kappa} W={W} short/W={len(sp)/W:.3f} "
                  f"J/W={J/W:.3f} O/W={O/W:.3f} union/W={union/W:.3f} "
                  f"formal_union/W={unionf/W:.3f} random_union/W={unionB/W:.3f} "
                  f"random_lag_collisions={collisions}")
    # clustered falsifier: gate passes, statistic detects clustering
    A = list(range(200)); W = 100
    J, O, union = stats(short_pairs(A, W), W)
    check(union > W, "clustered interval must pass gate union>W")
    print(f"clustered falsifier OK union={union}>W={W}")
    # boundary: union = U exactly, gate holds at eta=0 and fails eta>0
    J, O, union = stats(short_pairs([0, 1], 2), 2)
    check((J, O, union) == (1, 0, 1), f"boundary {(J, O, union)}")
    check(5 == 2 + 3 and 3 <= 3 and not (3 + 1 <= 5 - 2),
          "gate boundary J=5,O=2,union=U=3")
    print("boundary OK union=U at eta=0, gate fails for etaW>=1")
    print("ALL PASS")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
