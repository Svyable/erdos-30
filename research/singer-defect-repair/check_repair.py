#!/usr/bin/env python3
"""Exact replay of the localized Sidon repair and punctured Singer witnesses.

No use of floating point in any acceptance criterion. This does not
assert unbounded positive excess or a new record. The optional
--full-scan reproduces the unpunctured q=199 orbit optimum.
"""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'singer-gap-unbounded'))
from check_dilates import singer, best_dilate


def require(ok, message):
    if not ok:
        raise ValueError(message)


def histogram(A, color):
    return Counter(color(y-x) for x, y in combinations(sorted(A), 2))


def excess(A, color):
    return sum(m-1 for m in histogram(A, color).values())


def energy(A, color):
    return 2*sum(m*(m-1) for m in histogram(A, color).values())


def repair(A, W, color, local):
    source = set(A) - set(W) if local else set(A)
    seen, cut = set(), set()
    for x,y in combinations(sorted(source), 2):
        d = color(y-x)
        if d in seen:
            cut.add(x)
        else:
            seen.add(d)
    return set(A) - set(W) - cut


def sidon(A):
    vals = sorted(A)
    sums = [x+y for j,x in enumerate(vals) for y in vals[j:]]
    return len(sums) == len(set(sums))


def repair_controls():
    cases = strict = 0
    for mask in range(1<<9):
        A = {i+1 for i in range(9) if mask>>i & 1}
        for N in range(10):
            W = {x for x in A if x>N}
            for color in (lambda x:x, lambda x:min(x,11-x)):
                r = len(W)
                d = excess(A,color)
                e = energy(A,color)
                dl = excess(A-W,color)
                el = energy(A-W,color)
                require(dl<=d and el<=e, "local budget grew")
                require(4*d<=e and 4*dl<=el, "energy bound")
                for local,dd,ee in ((False,d,e),(True,dl,el)):
                    B = repair(A,W,color,local)
                    require(B<=A-W and sidon(B), "repair incorrect")
                    require(len(B)+r+dd>=len(A), "deficiency budget")
                    require(len(B)+r+ee//4>=len(A), "energy budget")
                    if local:
                        for C in range(1,4):
                            if C+r+ee//4<=len(A) and N<=(len(A)-C-r-ee//4)**2:
                                require(len(B)>=C and (len(B)-C)**2>=N,"sharp endpoint")
                strict += dl<d
                cases+=1
    require(strict>0,"no strict localization witness")
    print(f"{cases} repair/window/color cases; {strict} strict local-defect improvements")


def corr_controls():
    cases = 0
    # For all binary subsets of the following perfect-difference-size
    # groups, compare independent ordered modular differences with
    # the unordered color histogram, including NON-perfect sets.
    for k in (2,3,4,5):
        M=k*k-k+1
        for A in combinations(range(M),k):
            c=Counter((x-y)%M for x in A for y in A)
            E=sum(v*v for v in c.values())
            color=lambda d:min(d,M-d)
            delta=energy(A,color)
            require(E-(2*k*k-k)==delta,"cyclic energy identity")
            require(4*excess(A,color)<=delta,"cyclic energy repair")
            require((delta==0)==(len(c)==M and c[0]==k and all(c.get(h,0)==1 for h in range(1,M))),"PDS threshold")
            cases+=1
    print(f"{cases} exhaustive cyclic correlation/energy identities")


def punctured_cut(q,u,i,r):
    M,D,_=singer(q)
    require(gcd(u,M)==1, "nonunit")
    marks=sorted(u*x%M for x in D)
    k=len(marks)
    cut_start=marks[(i+r+1)%k]
    deleted={marks[(i+j)%k] for j in range(1,r+1)}
    # Shift the first retained mark after the removed arc to 1.
    A={1+(x-cut_start)%M for x in marks}
    W={1+(x-cut_start)%M for x in deleted}
    B=sorted(A-W)
    N=B[-1]
    require(len(B)==q+1-r and B[0]==1 and sidon(B),"punctured Sidon cut")
    require(W=={x for x in A if x>N}, "wrong suffix cut")
    require(energy(B,lambda d:min(d,M-d))==0,"retained collisions")
    return M,N,len(B),A,W


def improved_margin(N0,N,r):
    # (k-r)-sqrt(N) > k-sqrt(N0), with exact integer comparison.
    s=N0-N-r*r
    return s>0 and s*s>4*r*r*N


def punctured_controls():
    # Independently found by exhaustive unit scans with r<=6.
    # Replay just these exact witnesses; no claim of historical optimality.
    rows=(
        (23,33,22,1,426,373,23),
        (43,203,40,2,1597,1431,42),
        (71,334,53,1,4479,4331,71),
        (101,2289,59,1,9219,8898,101),
        (127,574,13,2,14960,14349,126),
        (199,6856,19,1,37357,36817,199),
        (251,4058,200,1,60062,59050,251),
    )
    for q,u,i,r,N0,Nexpected,kexpected in rows:
        M,N,k,A,W=punctured_cut(q,u,i,r)
        require((N,k)==(Nexpected,kexpected),("witness changed",q,N,k))
        require(improved_margin(N0,N,r),"not an improvement")
        C=7 if q in (199,251) else 0
        if C:
            require(k>C and (k-C)**2>N,"strict surplus")
            require(len(A)-C-r>=0 and N<=(len(A)-C-r)**2,"sharp endpoint")
        print(f"q={q}: delete {r}, N={N}, card={k}, improves unpunctured N={N0}")
        if q==199:
            # A non-PDS seed with the same retained Sidon set: replace
            # the discarded mark by another mark inside the forbidden
            # suffix. The local energy sees no collateral repair cost.
            B=A-W
            changed=None
            for x in range(N+1,M+1):
                if x in A:
                    continue
                E=energy(B|{x},lambda d:min(d,M-d))
                if E>0:
                    changed=x,E
                    break
            require(changed is not None,"non-PDS control missing")
            x,E=changed
            require(energy(B,lambda d:min(d,M-d))==0 and (len(B)-7)**2>N,"localized witness")
            print(f"non-PDS seed: discarded suffix mark {x}, global energy excess {E}, retained excess 0")
    if '--full-scan' in sys.argv:
        _,gap,_,_,M=best_dilate(199)
        require(M-gap+1==37357,"unpunctured orbit optimum mismatch")
        print("exhaustive unpunctured q=199 orbit optimum replayed")


if __name__=='__main__':
    repair_controls()
    corr_controls()
    punctured_controls()
    print("PASS: defect repair, localized energy, punctured witnesses")
