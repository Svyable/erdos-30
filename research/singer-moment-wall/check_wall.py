#!/usr/bin/env python3
"""Exact controls for the Singer moment obstruction and reconstruction.

No claimed Singer counterexample: the nonzero profiles are abstract,
not occupancies of a perfect difference set. The reconstructed binary
sets below are checked independently. All tests survive Python -O.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "singer-gap-unbounded"))
from check_dilates import singer  # existing independent GF(p^3) constructor


def require(ok, why):
    if not ok:
        raise ValueError(why)


def moments(h):
    return tuple(sum(n * x**r for x, n in h.items()) for r in range(3))


def expected(q, L):
    return q*q+q+1, (q+1)*L, L*L+q*L


def three_atoms(C, t):
    q = 1+(C+1)*t
    m = t*(q-C+1)
    h = Counter({C-1: C*(m+1), C: (C+1)*q+2-2*C, 2*C: m})
    require(min(h.values()) > 0, "nonpositive weight")
    require(moments(h) == expected(q, C*q), ("moments", C,t))
    return q,h


def split_to_staircase(C,t):
    q,h = three_atoms(C,t)
    for i in range(1,C):
        h[C+i] += C*(C+1)
        h[C-1] += C*i*(C-i)
        h[C] -= (C+1)*(i+1)*(C-i)
        h[2*C] -= i*(i+1)
    require(moments(h)==expected(q,C*q), "quadratic split")
    require(min(h.values())>=2, ("staircase budget",C,t))
    # Every ascending and descending step uses one at intermediate levels.
    # Add q-(C+1) oscillations between C-1 and C to match the exact count
    # of q rises and q falls for a PDS window.
    extra = q-(C+1)
    h[C-1] -= extra
    h[C] -= extra
    require(min(h.values())>=2, ("oscillation budget",C,t))
    runs = [(C-1,1),(C,1)]*extra
    runs += [(v,h[v]-(C-1<v<2*C)) for v in range(C-1,2*C+1)]
    runs += [(v,1) for v in range(2*C-1,C-1,-1)]
    require(all(n>0 and 1<=v<=2*C for v,n in runs),"bad run")
    hist = Counter()
    for v,n in runs:
        hist[v]+=n
    require(moments(hist)==expected(q,C*q), "run moments")
    steps = [runs[(j+1)%len(runs)][0]-v for j,(v,_) in enumerate(runs)]
    require(set(steps)<= {-1,0,1}, "non-Lipschitz")
    require(steps.count(1)==steps.count(-1)==q, "adjacent counts")
    return q,runs


def windows(a,L):
    M=len(a)
    v=sum(a[:L])
    out=[]
    for t in range(M):
        out.append(v)
        v+=a[(t+L)%M]-a[t]
    require(v==out[0], "cycle")
    return out


def reconstruct(X,L,k):
    M=len(X)
    require(gcd(L,M)==1 and 1<=L<=M,"coprimality required")
    require(sum(X)==k*L,"wrong total")
    a=[0]*M
    t=0
    for j in range(M):
        u=(t+L)%M
        v=a[t]+X[(t+1)%M]-X[t]
        if j==M-1:
            require(u==0 and v==0,"nonclosing cycle")
        else:
            a[u]=v
        t=u
    d=windows(a,L)[0]-X[0]
    require(d%L==0, "integrality")
    a=[v-d//L for v in a]
    require(sum(a)==k and windows(a,L)==X,"inverse")
    return a


def corr(x,h):
    return sum(v*x[(t+h)%len(x)] for t,v in enumerate(x))


def target(q,L,h):
    M=q*q+q+1
    # Count the intersection of the two cyclic windows.
    cap=sum((j+h)%M<L for j in range(L))
    return L*L+q*cap


def check_pds(q,D):
    M=q*q+q+1
    a=[int(t in D) for t in range(M)]
    require(sum(a)==q+1, "PDS size")
    require(all(corr(a,h)==1+(q if h==0 else 0) for h in range(M)), "PDS")
    cases=0
    for L in range(1,M+1):
        if gcd(L,M)!=1:
            continue
        X=windows(a,L)
        require(sum(X)==(q+1)*L,"first moment")
        require(all(corr(X,h)==target(q,L,h) for h in range(M)), "full covariance")
        require(reconstruct(X,L,q+1)==a, "PDS roundtrip")
        cases+=1
    return cases


def main():
    histcases=0
    for C in range(2,25):
        for t in (1,2,7,19,C**3+1):
            three_atoms(C,t)
            histcases+=1
    staircases=0
    for C in range(2,11):
        for t in (C**3+1,C**3+2):
            split_to_staircase(C,t)
            staircases+=1
    # Genuine PDS at q=7 has exactly these moment budgets. Our abstract
    # nonempty profile has the same mass, first and second moments and
    # exactly 7 rises/falls, but not the full lag covariance.
    q,runs=split_to_staircase(2,2)
    X=[v for v,n in runs for _ in range(n)]
    L=2*q
    require(min(X)>=1 and len(X)==57 and sum(X)==112, "small wall")
    require(corr(X,0)==target(q,L,0) and
            corr(X,1)==target(q,L,1),"zero/one lag controls")
    bad=next((h for h in range(2,len(X)) if corr(X,h)!=target(q,L,h)),None)
    require(bad is not None,"unexpected PDS profile")
    a=reconstruct(X,L,q+1)
    require(any(v not in (0,1) for v in a),"nonbinary control")
    print(f"q=7, L=14: positive profile; lag {bad}: actual={corr(X,bad)}, "
          f"PDS target={target(q,L,bad)}; reconstructed support not binary.")
    n=0
    for p in (2,3,5,7):
        M,D,_=singer(p)
        require(M==p*p+p+1, "modulus")
        n+=check_pds(p,D)
    # General inverse is stronger than a PDS test: integer a can include
    # negative coefficients. Equal sum of squares and sum is the rigidity gate.
    a=[2,-1,1,0,1,0,1]
    X=windows(a,3)
    require(reconstruct(X,3,sum(a))==a,"signed inverse")
    require(sum(v*v for v in a)>sum(a),"binary gate")
    print(f"PASS: {histcases} exact histograms; {staircases+1} positive "
          f"staircase profiles; {n} PDS coprime-window roundtrips; signed "
          "inverse and full-covariance falsifier.")


if __name__=="__main__":
    main()
