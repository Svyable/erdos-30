#!/usr/bin/env python3
"""Exact integer controls for global lag collision tariffs."""
from itertools import combinations
from math import comb

def need(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def ledger(A, P):
    D = {v-u: (u,v) for u,v in combinations(sorted(A),2)}
    need(len(D)==comb(len(A),2),"Sidon difference uniqueness")
    L = [{abs(a-y) for a in A if a!=y and abs(a-y) not in D} for y in P]
    U = set().union(*L)
    B = sum(p+q in D and p-q in D and
            not set(D[p+q]).intersection(D[p-q])
            for q,p in combinations(sorted(U),2))
    S = sum(len(a&b)==3 for a,b in combinations(L,2))
    C = sum(abs(y-z) in D for y,z in combinations(P,2))
    F = [set(combinations(sorted(l),3)) for l in L]
    G = set().union(*F)
    H = sum(map(len,F))
    need(H<=len(G)+min(B,S),"actual pool tariff")
    need(S<=C,"spent conflict cap")
    return H,len(G),B,S

A = [2,10,50,250]
P = [154,146,106,-94]
need(ledger(A,P)==(16,13,3,6),"difference tariff sharp")
need(ledger(A,P[:1])==(4,4,3,0),"saturated pair tariff wins")

total=0
for n in range(2,13):
    A=[2*5**i for i in range(n)]
    D={v-u for u,v in combinations(A,2)}
    need(len(D)==comb(n,2),"radix Sidon")
    cnt=0
    for u,v in combinations(A,2):
        d=v-u
        C=set(A)-{u,v}
        good=0
        for c,e in combinations(sorted(C),2):
            need((c+e-d)%2==0,"integral center")
            y=(c+e-d)//2
            z=y+d
            L=lambda y:{abs(a-y) for a in A if a!=y and abs(a-y) not in D}
            need(len(L(y)&L(z))==3,"simultaneous saturation")
            good+=1
        need(good==comb(n-2,2),"fiber cardinal")
        cnt+=good
    need(cnt==6*comb(n,4),"global count")
    total+=cnt
print("global tariff controls PASS; simultaneous fibers:",total)
