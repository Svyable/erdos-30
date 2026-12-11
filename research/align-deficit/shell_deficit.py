#!/usr/bin/env python3
"""Exact shell-deficit computation for C-ALIGN (Erdos #30, internal).

For an atom cluster pair (L0,R0') and subcluster quantile q, threshold t:
  deficit(q,t) = #{l+r'>t : l in L_q, r' in R_q'}
                 - |Delta(L0) cap (t,S_q]| - |Delta(R0') cap (t,S_q]|
where S_q = max L_q + max R_q'.  Bulk owners + missing present >= deficit
(Lean: AlignShell.shell_deficit_le_bulk_add_missing, modulo cont-profile
shell error o(w^2) in the profile application).

Families:
 (a) actual Sidon clusters (Bose-Chowla, greedy), L0=R0'=S;
 (b) synthetic multi-scale cluster *distributions* (NOT Sidon: congruent
     clusters repeat differences), k geometric clusters, equal mass.
     Shows single-scale / distribution-only tail pricing decays like 1/k,
     so Sidon difference-disjointness is an essential input.
"""
import json, math, random

def max_deficit(L, R, pair_count=False):
    m = len(L); Ls = sorted(L); Rs = sorted(R)
    if pair_count:
        diffL = sorted(b-a for a in L for b in L if a < b)
        diffR = sorted(b-a for a in R for b in R if a < b)
    else:
        diffL = sorted({b-a for a in L for b in L if a < b})
        diffR = sorted({b-a for a in R for b in R if a < b})
    import bisect
    best = (-10**18, None)
    for n in range(max(2, m//2), m+1):
        Lq, Rq = Ls[:n], Rs[:n]
        S = Lq[-1] + Rq[-1]
        sums = sorted(a+b for a in Lq for b in Rq)
        # candidate thresholds: distinct sums and S
        cand = sorted(set(sums + [S]))
        for t in cand:
            tail = len(sums) - bisect.bisect_right(sums, t)
            shell = (bisect.bisect_right(diffL, S) - bisect.bisect_right(diffL, t)
                     + bisect.bisect_right(diffR, S) - bisect.bisect_right(diffR, t))
            d = tail - shell
            if d > best[0]:
                best = (d, {"n": n, "q": n/m, "t": t, "S": S,
                            "tail": tail, "shell": shell})
    return best[0]/m**2, best[1]

def bose_chowla(p):
    def mul(u, v, a, b):
        return ((u[0]*v[0]-u[1]*v[1]*b) % p,
                (u[0]*v[1]+u[1]*v[0]-u[1]*v[1]*a) % p)
    for a in range(p):
        for b in range(1, p):
            if all((x*x+a*x+b) % p != 0 for x in range(p)):
                break
        else:
            continue
        break
    M = p*p - 1
    fac, m, d = [], M, 2
    while d*d <= m:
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
                r = mul(r, u, a, b)
            u = mul(u, u, a, b)
            e >>= 1
        return r
    theta = None
    for c0 in range(p):
        for c1 in range(1, p):
            u = (c0, c1)
            if all(pw(u, M//q) != (1, 0) for q in fac):
                theta = u
                break
        if theta:
            break
    assert theta
    A, cur = [], (1, 0)
    for i in range(M):
        if cur[1] == theta[1]:
            A.append(i)
        cur = mul(cur, theta, a, b)
    assert len(A) == p
    return A


    return A

def greedy(m, seed=1):
    # greedy Sidon: add smallest x keeping differences distinct
    S = [0]; diffs = set(); x = 1
    while len(S) < m:
        nd = [x-s for s in S]
        if all(d not in diffs for d in nd):
            S.append(x); diffs.update(nd)
        x += 1
    return S

def is_sidon(S):
    d = [b-a for a in S for b in S if a < b]
    return len(d) == len(set(d))

def multiscale(k, n_per=40, ratio=8, seed=7):
    """k congruent uniform clusters, geometric locations. NOT Sidon."""
    rng = random.Random(seed)
    width = n_per**2 // 2
    pts = []
    loc = 0
    for i in range(k):
        pts += [loc + rng.randrange(width) for _ in range(n_per)]
        loc = (loc + width) * ratio
    return pts

out = {}
for p in [31, 61, 101, 199]:
    S = bose_chowla(p)
    assert is_sidon(S)
    coeff, info = max_deficit(S, S)
    out[f"bose_chowla_p{p}"] = {"m": p, "width": max(S),
                                "deficit_coeff": coeff, "argmax": info}
for m in [30, 50, 80]:
    S = greedy(m)
    assert is_sidon(S)
    coeff, info = max_deficit(S, S)
    out[f"greedy_m{m}"] = {"m": m, "width": max(S),
                           "deficit_coeff": coeff, "argmax": info}
for k in [1, 2, 3, 4, 6, 8]:
    S = multiscale(k)
    coeff, info = max_deficit(S, S, pair_count=True)
    out[f"multiscale_dist_k{k}"] = {"m": len(S), "width": max(S),
                                    "sidon": is_sidon(S),
                                    "deficit_coeff": coeff, "argmax": info}
print(json.dumps(out, indent=2))
with open("results.json", "w") as f:
    json.dump(out, f, indent=2)
