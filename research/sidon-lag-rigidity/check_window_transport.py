#!/usr/bin/env python3
"""Independent integer checks for sliding-window transport. No float arithmetic."""
from itertools import combinations
from math import isqrt

def need(ok, label):
    if not ok:
        raise RuntimeError(label)

def rulers(A,D,next_mark,N):
    yield A,D
    for v in range(next_mark,N+1):
        new={v-a for a in A}
        if not D&new:
            yield from rulers(A+[v],D|new,v+1,N)

cases=intervals=diffs=bins=0
for N in range(1,21):
    M=N+1
    for A,D in rulers([0],set(),1,N):
        n=len(A)
        for H in (1,2,3,5,max(1,isqrt(N)),N+1):
            t=N+H
            w=[0]*t
            for a in A:
                for j in range(a,a+H):
                    w[j]+=1
            need(sum(w)==n*H,"first moment")
            need(sum(x*x for x in w)<=n*H+H*(H-1),"second moment")
            err=t*(n*H+H*(H-1))-(n*H)**2
            E=isqrt(err)
            if E*E<err:
                E+=1
            need(E*E>=err,"error certificate")
            sn=n*H*H+E*M # S times M H
            cases+=1
            for l in range(-1,N+2):
                for r in range(l-1,N+2):
                    c=sum(l<=a<=r for a in A)
                    m=max(0,min(N,r)-max(0,l)+1)
                    need(c*M*H<=n*m*H+sn,"interval upper")
                    need(c*M*H>=n*m*H-2*sn,"interval lower")
                    intervals+=1
            for l in range(1,N+1):
                c=z=0
                for r in range(l,N+1):
                    c+=r in D
                    z+=M-r
                    need(c*M*M*H>=n*n*z*H-4*n*sn*M,"difference interval")
                    diffs+=1
            for K in (2,3,5,8):
                cnt=[0]*K
                for d in range(1,N+1):
                    if d not in D:
                        cnt[(K*d-1)//N]+=1
                for i,m in enumerate(cnt):
                    need(m*M*H*K*K<=(i+1)*N*M*H+M*H*K*K+
                         abs(M-n*n)*N*H*K*K+4*n*sn*K*K,"bin mass")
                    bins+=1
need((cases,intervals,diffs,bins)==(55116,13305066,8987166,992088),
     "enumeration drift")
print(f"window transport PASS: {cases} moments, {intervals} intervals, {diffs} differences, {bins} bins")
