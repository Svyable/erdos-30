#!/usr/bin/env python3
"""Exact short inverse, signed energy gate, and new finite Singer cut.
All checks use integer arithmetic; no claim of asymptotic resolution."""
from collections import Counter
from itertools import product
from pathlib import Path
from math import gcd
import sys
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'singer-gap-unbounded'))
from check_dilates import singer, best_dilate, unwrap_at_largest_gap

def require(ok,msg):
    if not ok:
        raise ValueError(msg)

def window(a,L):
    M=len(a)
    v=sum(a[:L])
    X=[]
    for t in range(M):
        X.append(v)
        v += a[(t+L)%M]-a[t]
    require(v==X[0],"cycle")
    return X

def inverse(X,L,K,k):
    M=len(X)
    require(L*K==M-1 and sum(X)==L*k and gcd(L,M)==1,"inverse hypotheses")
    # Compute successive K-window sums on the L-step permutation in O(M).
    t=0
    val=sum(X[(1+j*L)%M] for j in range(K))
    first=val
    a=[0]*M
    for j in range(M):
        a[t]=k-val
        val+=X[(t+1+K*L)%M]-X[(t+1)%M]
        t=(t+L)%M
    require(t==0 and val==first,"inverse cycle")
    return a

def correlation(a):
    M=len(a)
    sparse=[(i,x) for i,x in enumerate(a) if x]
    c=[0]*M
    for i,x in sparse:
        for j,y in sparse:
            c[(j-i)%M]+=x*y
    return c

def verify_gate(a,k):
    M=len(a)
    require(M==k*k-k+1 and sum(a)==k,"gate hypotheses")
    c=correlation(a)
    E=sum(x*x for x in c)
    base=2*k*k-k
    penalty=(c[0]-k)*(c[0]+k-1)+sum(x*(x-1) for x in c[1:])
    require(E-base==penalty and penalty>=0,"energy identity")
    pds=all(x in (0,1) for x in a) and c==[k]+[1]*(M-1)
    require((E<=base)==pds,"false scalar gate")
    return E,pds

def replay():
    count=0
    pds=0
    minbad=None
    for a in product(range(-1,3),repeat=7):
        if sum(a)!=3: continue
        E,ok=verify_gate(a,3)
        if not ok: minbad=E if minbad is None else min(minbad,E)
        count+=1; pds+=ok
    require(pds==14,"q=2 PDS control")
    print(f"signed vectors: {count}; PDS: {pds}; first non-PDS energy: {minbad}, threshold 15")
    n=0
    for q in (2,3,5,7,11,13,17,19,23,29,31):
        M,D,_=singer(q)
        a=[int(i in D) for i in range(M)]
        E,ok=verify_gate(a,q+1)
        require(ok,"Singer energy")
        for C in range(1,q+2):
            if (q+1)%C: continue
            L=C*q; K=(q+1)//C
            X=window(a,L)
            require(inverse(X,L,K,q+1)==a,"short inverse left")
            # arbitrary signed X with correct mass, not necessarily valid occupancy
            Y=X[:]
            Y[0]+=2; Y[1]-=2
            b=inverse(Y,L,K,q+1)
            require(window(b,L)==Y and sum(b)==q+1,"short inverse right")
            verify_gate(b,q+1)
            n+=1
    print(f"short inverse roundtrips: {n} genuine and {n} signed mutations")
    # Fixed affine-orbit cut at q=199, no asymptotic assertion.
    q=199
    original,gap,u,D,M=best_dilate(q)
    C=max(c for c in range(1,q+2) if (q+1)%c==0 and c*q<gap)
    L=C*q; K=(q+1)//C
    points=sorted(D)
    gaps=[y-x for x,y in zip(points,points[1:])]+[points[0]+M-points[-1]]
    j=gaps.index(max(gaps))
    # After shifting the earlier end of largest gap to M-1,
    # the interval [0,gap-2] has no point.
    shift=(points[j]+1)%M
    A={(x-shift)%M for x in D}
    a=[int(t in A) for t in range(M)]
    X=window(a,L)
    require(X[0]==0 and inverse(X,L,K,q+1)==a,"empty profile")
    E,ok=verify_gate(a,q+1)
    require(ok and E==2*(q+1)**2-(q+1),"finite energy witness")
    cut=unwrap_at_largest_gap(D,M)
    N=cut[-1]
    sums=[x+y for i,x in enumerate(cut) for y in cut[i:]]
    require(len(cut)==q+1 and len(set(sums))==len(sums),"integer Sidon")
    print(f"q={q} M={M} unit={u} gap={gap} C={C} L={L} K={K} E={E} h({N})>={len(cut)}")
    print("PASS: exact scalar gate, signed inverse and zero-containing profile")

if __name__=='__main__':
    replay()
