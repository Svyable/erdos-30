#!/usr/bin/env python3
"""Bulk-touch attack: gap-embedding present-horn scan.

Bose-Chowla cyclic Sidon set A in [0,N), translate clustered at the ends,
embed in [0,N+s) (left/right gap split s1/s2, s1+s2=s).  The wrap set
shifts by s: W_s = W + s, so present density is a function of total gap
only, while d_N/v_N/endpos depend on the split.  Exact integer Sidon /
present / owner-location counts; float only for c_N, d_N, v_N (boxcar,
H = round(N^{3/4}), v_N = (N^{1/4}/2) V, budget = 1 - 2 sqrt(2)/3).
Replayable: python3 gap_embed.py  (writes results.json beside itself)."""
import json, math, os
import numpy as np

BUDGET = 1 - 2 * math.sqrt(2) / 3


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
    return A, M


def measure(A, N):
    A = np.array(sorted(A))
    k = len(A)
    H = round(N ** 0.75)
    iu = np.triu_indices(k, 1)
    diffs = np.abs((A[:, None] - A[None, :])[iu])
    assert len(set(diffs.tolist())) == len(diffs), "not Sidon"
    owner = {}
    As = sorted(A.tolist())
    for i, x in enumerate(As):
        for y in As[i+1:]:
            owner[y-x] = (x, y)
    dset = set(owner)
    dN = N**0.25 * sum((H-d)/(H*H) for d in range(1, H) if d not in dset)
    ind = np.zeros(N)
    ind[A] = 1
    pre = np.concatenate([[0], np.cumsum(ind)])
    J = np.arange(N+H-1)
    lo = np.clip(J-H+1, 0, N-1)
    hi = np.clip(J, 0, N-1)
    cnt = pre[hi+1] - pre[lo]
    V = float(((cnt/H - k/(N+H-1))**2).sum())
    vN = (N**0.25/2) * V
    return dict(k=k, H=H, c=(k-math.sqrt(N))/N**0.25, dN=dN, vN=vN,
                v_excess=vN-BUDGET), owner


def wrap_stats(A, N, owner):
    A = sorted(A)
    w = max(1, round(N**0.25/math.sqrt(2)))
    L, R = A[:w], A[-w:]
    Lset, Rset = set(L), set(R)
    W = {l+N-r for l in L for r in R}
    present = W & set(owner)
    internal = bulk = cross = 0
    for u in present:
        x, y = owner[u]
        if (x in Lset and y in Lset) or (x in Rset and y in Rset):
            internal += 1
        elif (x in Lset and y in Rset) or (x in Rset and y in Lset):
            cross += 1
        else:
            bulk += 1
    return dict(w=w, endpos_L=L[-1], endpos_R=N-1-R[0], wrap_size=len(W),
                present=len(present),
                present_density=len(present)/len(W),
                owners_internal=internal, owners_bulk=bulk,
                owners_cross=cross)


def main():
    out = {}
    for p in (101, 199):
        A, N = bose_chowla(p)
        w = max(1, round(N**0.25/math.sqrt(2)))
        best = None
        for s in range(N):
            T = sorted((a-s) % N for a in A)
            key = (max(T[w-1], N-1-T[-w]), T[w-1]+N-1-T[-w])
            if best is None or key < best[0]:
                best = (key, s, T)
        _, shift, T = best
        L, R = T[:w], T[-w:]
        diffs = {y-x for i, x in enumerate(T) for y in T[i+1:]}
        W0 = [l+N-r for l in L for r in R]
        assert len(set(W0)) == w*w
        Smax = int(N**0.75)
        scan = [(sum(1 for u in W0 if u+s in diffs), s)
                for s in range(Smax+1)]
        mean_pres = sum(pr for pr, _ in scan)/len(scan)
        # gaps with present >= 98%: optimise split for v_excess (coarse)
        rows = []
        for pres, s in scan:
            if pres < 0.98*w*w:
                continue
            cand = list(range(0, s+1, max(1, s//40))) + [s]
            scored = []
            for s1 in cand:
                m, _ = measure([a+s1 for a in T], N+s)
                scored.append((m['v_excess'], s1, m))
            scored.sort(key=lambda t: t[0])
            _, s1, m = scored[0]
            _, owner = measure([a+s1 for a in T], N+s)
            ws = wrap_stats([a+s1 for a in T], N+s, owner)
            rows.append(dict(gap=s, left_gap=s1, right_gap=s-s1, **m, **ws))
        rows.sort(key=lambda r: r['v_excess'])
        m0, owner0 = measure(T, N)
        out[f'p{p}'] = dict(
            p=p, N=N, shift=shift, base={**m0, **wrap_stats(T, N, owner0)},
            gap_scan_S=Smax, mean_present_over_gap=mean_pres,
            mean_density=mean_pres/(w*w),
            gaps_present_ge_98pct=sum(1 for pr, _ in scan
                                      if pr >= 0.98*w*w),
            best_by_v=rows[:5])
        b = out[f'p{p}']['base']
        print(f"p={p} N={N} w={w} base c={b['c']:.3f} d={b['dN']:.3f} "
              f"v_excess={b['v_excess']:.3f} present={b['present']}/{w*w}")
        print(f"  gap scan s<={Smax}: mean present density "
              f"{mean_pres/(w*w):.3f}, gaps>=98%: "
              f"{out[f'p{p}']['gaps_present_ge_98pct']}")
        for r in rows[:5]:
            print(f"  gap {r['gap']} split {r['left_gap']}/{r['right_gap']} "
                  f"present {r['present']}/{r['wrap_size']} "
                  f"owners int/bulk/cross {r['owners_internal']}/"
                  f"{r['owners_bulk']}/{r['owners_cross']} c={r['c']:.3f} "
                  f"d={r['dN']:.3f} v_excess={r['v_excess']:.3f} "
                  f"endpos {r['endpos_L']}/{r['endpos_R']} H={r['H']}")
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        'results.json')
    json.dump(out, open(path, 'w'), indent=1)


if __name__ == '__main__':
    main()
