#!/usr/bin/env python3
"""Exact finite regression of cross-endpoint rank obstruction.

The check is not a proof of the near-ceiling profile or the external
owner cap. All tests use explicit exceptions, including under -O.
"""
from itertools import combinations

def need(ok, msg):
    if not ok:
        raise ValueError(msg)

def diffs(A):
    return {y-x for x,y in combinations(sorted(A),2)}

def sidon(A):
    return len(diffs(A))==len(A)*(len(A)-1)//2

def cross(L,R):
    return {l+r for l in L for r in R}

def tails(A,t):
    return {a for a in A if a>=t}

def check(L,R):
    need(sidon(L) and sidon(R),"not Sidon")
    C=cross(L,R)
    need(len(C)==len(L)*len(R),"cross sums not injective")
    DL,DR=diffs(L),diffs(R)
    U=C-(DL|DR)
    rows=0
    for l in L:
        need(sum(l+r in DL for r in R)<=len(tails(L,l)),"same-side cap")
        need(sum(l+r in DR for r in R)<=2*len(tails(R,l)),"other-side cap")
        rows+=1
    for r in R:
        need(sum(l+r in DR for l in L)<=len(tails(R,r)),"swapped same-side cap")
        need(sum(l+r in DL for l in L)<=2*len(tails(L,r)),"swapped other-side cap")
        rows+=1
    for t in sorted(L|R):
        H,J=tails(L,t),tails(R,t)
        h,j=len(H),len(J)
        need(2*(h*len(R)+len(L)*j)<=
             2*len(U)+(h+j)**2+4*h*j+h+j+4*len(H&J),"bilateral budget")
    if len(L)==len(R)>=2:
        m=len(L)
        need(m*m<=4*len(U)+m+14,"quarter-square")
    return U,rows

def interval(A,X,Y,a,b):
    need(sidon(A) and X<=A and Y<=A and max(X)<min(Y),"endpoint input")
    L={x-a for x in X}; R={b-y for y in Y}
    need(min(L|R)>=0,"negative offsets")
    U,rows=check(L,R)
    need(diffs(L)==diffs(X) and diffs(R)==diffs(Y),"reflection")
    H=max(cross(L,R))
    DA=diffs(A)
    missing=H-sum(1<=d<=H for d in DA)
    external=U&DA
    need(len(U)<=1+missing+len(external),"owner bill")
    for d in external:
        owners=[(x,y) for x,y in combinations(sorted(A),2) if y-x==d]
        need(len(owners)==1,"non-unique owner")
        x,y=owners[0]
        need(not(x in X and y in X) and not(x in Y and y in Y),"internal owner")
    if len(X)==len(Y)>=2:
        m=len(X)
        need(m*m<=4*(missing+len(external))+m+18,"actual bill")
    return rows,len(external),len(U)

cases=rows=ext=0
# All genuine Sidon subsets of a 14-site interval, all separated
# nonempty endpoint clusters of equal size obtained by trimming ends.
for mask in range(1<<14):
    A={i+1 for i in range(14) if mask>>i&1}
    if len(A)<4 or not sidon(A): continue
    aa=sorted(A)
    for m in range(2,len(A)//2+1):
        X=set(aa[:m]);Y=set(aa[-m:])
        r,e,u=interval(A,X,Y,min(A),max(A))
        rows+=r;ext+=e;cases+=1

# Offset sets with polynomial and exponentially spread diameters.
# Powers of two have unique positive differences; parity of exponents
# gives disjoint clusters from the same true ruler.
for m in (2,3,6,12,20,40):
    A={2**i for i in range(2*m)}
    aa=sorted(A)
    X,Y=set(aa[:m]),set(aa[-m:])
    r,e,u=interval(A,X,Y,min(A),max(A))
    rows+=r;ext+=e;cases+=1
    print(f"geometric m={m}: U={u}, guaranteed={max(0,(m*m-m-14+3)//4)}")
# Independent unequal rows: also check general bilateral inequality.
L={0,1,4}; R={0,10,100,1000}
_,r=check(L,R);rows+=r;cases+=1
# Non-Sidon/noninjective relaxation is false.
m=20
L=R=set(range(m))
U=cross(L,R)-(diffs(L)|diffs(R))
need(m*m>4*len(U)+m+14,"relaxation falsifier failed")
print(f"PASS: {cases} exact instances, {rows} row checks, {ext} actual external-owner checks")
