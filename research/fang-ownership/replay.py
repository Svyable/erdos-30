#!/usr/bin/env python3
"""Exact controls for Fang, Hexagon 2612.01079v1, section 2."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb, isqrt

def counts(A):
    return Counter(b-a for a,b in combinations(sorted(A),2))

def block_law(m):
    L=m*m*(m-1)+1; N=m*L
    u=F(m*(m-1),L*(L-1)); v=F(m*m,L*L)
    for d in range(1,N):
        e=m*(L-d)*u+(m-1)*d*v if d<=L else (N-d)*v
        assert e<=1
        if d<=L: assert e==1-F(d,L*L)
    overlap=2*(m-2)*u*u*F((L-1)*L*(2*L-1),6)
    return L,N,overlap

A=[8,11,16,23,26,32,42,45,54]
L,N,_=block_law(3)
assert all(sum(i*L<a<=(i+1)*L for a in A)==3 for i in range(3))
assert not any((a+b)%2==0 and (a+b)//2 in A for a,b in combinations(A,2))
c=counts(A)
assert c[3]==3
assert 11-8==26-23==45-42
miss=sum((L-d) for d in range(1,L) if c[d]==0)
excess=sum((L-d)*max(c[d]-1,0) for d in range(1,L))
signed=sum((L-d)*(1-c[d]) for d in range(1,L))
collisions=sum(comb(n,2) for n in c.values())
assert (miss,excess,signed,collisions)==(65,65,0,12)
print("exact support member", A, "missing/excess/signed/collisions",miss,excess,signed,collisions)
for m in (2,3,4,8,16):
    print("block law", m, block_law(m))

# An auxiliary finite realization of Fang's distinct-column affine-row
# construction. Not the asymptotic sphere parameter choice in Theorem 2.3.
p=43046747; b=3; M=b*p; K=(isqrt(4*(M-b))+b)//2
assert p%2 and all(p%d for d in range(3,isqrt(p)+1,2))
assert p>3**16 and p>=b**3 and K==11365<=comb(16,8)
base=sum(3**i for i in range(4,10))
rectangle=[base+x+y for x in (1,3) for y in (9,27)]
assert rectangle==[29494,29512,29496,29514]
layer=[sum(3**i for i in I) for I in combinations(range(16),8)]
assert len(set(layer))==comb(16,8)
C=rectangle+[x for x in layer if x not in rectangle][:K-4]
assert len(set(C))==K
# Constant-weight ternary 0/1 digits imply modular AP-freeness:
# 2z and x+y are below 3^16<p and carry-free; equality forces x=y=z.
assert all(2*x<p for x in C)
assert rectangle[2]-rectangle[0]==rectangle[3]-rectangle[1]==2
s=F(K,b); v=(s-int(s))*(1-(s-int(s)))
u=(s*s-s+v)/(p*(p-1)); w=(s*s-v/(b-1))/(p*(p-1))
assert b*p*u<=1 and (M-p)*w<=1
sizes=[3789,3788,3788]; assert sum(sizes)==K
# Force both pairs into distinct rows, then fill the balanced row counts.
rows=[[rectangle[0],rectangle[2]],[rectangle[1],rectangle[3]],[]]
rest=iter(C[4:])
for i in range(b):
    rows[i].extend(next(rest) for _ in range(sizes[i]-len(rows[i])))
assert len(set().union(*map(set,rows)))==K
assert all(len(r)==sizes[i] for i,r in enumerate(rows))
print("AP-free column law",p,M,K,"expectation endpoints",b*p*u,(M-p)*w)
print("endpoint/middle repeated gap",rectangle[0]+1,rectangle[2]+1,p+rectangle[1]+1,p+rectangle[3]+1)
# Ceiling moment threshold: (3^(3/4)/4)^4 * (2sqrt(2)/3)^4.
assert F(27,256)*F(64,81)==F(1,12)
print("conditional ceiling missing-square threshold",F(1,12))
