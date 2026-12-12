#!/usr/bin/env python3
"""Exact regression for Fang's balanced block law, not full cover-zero."""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction

def histogram(a):
    return Counter(y-x for x,y in combinations(a,2))

def mask(a,n,w):
    b = set(x for x in a if w < x <= n-w)
    mid = histogram(sorted(b))
    end = Counter(y-x for x,y in combinations(a,2) if x not in b or y not in b)
    return max(end.values(),default=0)<=1 and not (mid.keys() & end.keys())

law = [a+b for a,b in product(combinations(range(1,6),2),combinations(range(6,11),2))]
hist = Counter()
bad = []
for a in law:
    r = histogram(a)
    hist.update(r)
    if max(r.values())>1:
        bad.append(a)
assert len(law)==100 and len(bad)==66
assert [hist[d] for d in range(1,10)]==[96,92,88,84,80,64,48,32,16]
assert sum(mask(a,10,1) for a in bad)==36
assert (1,3,6,9) in bad and mask((1,3,6,9),10,1)
a = (4,10,19,22,23,26,43,51,53)
assert all(sum(19*i < x <= 19*(i+1) for x in a)==3 for i in range(3))
assert all(x+z != 2*y for x,y,z in combinations(a,3))
assert mask(a,57,10)
mid = histogram([x for x in a if 10<x<=47])
assert mid[3]==mid[4]==2
for m in (2,3):
    L=m*m*(m-1)+1
    N=m*L
    u=Fraction(m*(m-1),L*(L-1))
    v=Fraction(m*m,L*L)
    for d in range(1,N):
        expected=m*(L-d)*u+(m-1)*d*v if d<=L else (N-d)*v
        assert expected<=1
        if m==2:
            assert expected==Fraction(hist[d],100)
print("PASS: 100 exact samples, 66 non-Sidon, 36 endpoint-mask survivors; AP-free N=57 witness")
