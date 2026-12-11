#!/usr/bin/env python3
"""Exhaustive finite replay of collision involution, local bounds, and block law."""
from collections import defaultdict
from itertools import combinations, product

def audit(a, lo, hi):
    by_gap = defaultdict(list)
    for x,y in combinations(a,2):
        by_gap[y-x].append((x,y))
    collisions = {(x,y,z,w) for ps in by_gap.values()
                  for (x,y),(z,w) in combinations(ps,2)}
    flip = lambda q: (q[0],q[2],q[1],q[3])
    short = {q for q in collisions if 2*(q[1]-q[0]) <= hi-lo}
    long = collisions-short
    rect = {q for q in collisions if q[1]<q[2]}
    ap = {q for q in collisions if q[1]==q[2]}
    assert {flip(q) for q in collisions} == collisions
    assert all(flip(flip(q)) == q and set(q)==set(flip(q)) for q in collisions)
    assert {flip(q) for q in long} <= short
    assert all((q[1]-q[0])+(q[2]-q[0])==q[3]-q[0] for q in collisions)
    for H in range((hi-lo)//2+1):
        tail={q for q in collisions if q[1]-q[0]>=hi-lo-H}
        head={q for q in collisions if q[1]-q[0]<=H}
        assert {flip(q) for q in tail} <= head
    for H in range((hi-lo+1)//2):
        tail = {flip(q) for q in collisions if q[1]-q[0] >= hi-lo-H}
        rectangles = {(x,c,b,e) for x,c in combinations(a,2)
                      for b,e in combinations(a,2)
                      if c<=lo+H and b>=hi-H and c-x==e-b
                      and c-lo+hi-e<=H}
        assert tail == rectangles
    assert len(collisions) == 2*len(rect)+len(ap)
    assert len(collisions) <= 2*len(short)
    assert bool(collisions)==bool(short)
    return len(collisions),len(short),len(rect),len(ap)

def main():
    n=eq=0
    for N in range(1,13):
        for mask in range(1<<N):
            a=[i for i in range(N) if (mask>>i)&1]
            c,s,_,_=audit(a,0,N-1)
            n+=1
            eq+=c>0 and c==2*s
    assert (n,eq)==(8190,264)
    law=[a+b for a,b in product(combinations(range(1,6),2),
                                 combinations(range(6,11),2))]
    totals=tuple(map(sum,zip(*(audit(a,1,10) for a in law))))
    assert totals==(108,88,30,48)
    a=(4,10,19,22,23,26,43,51,53)
    assert audit(a,1,57)==(2,2,1,0)
    print("PASS",n,"subsets;",eq,"nonzero sharp cases; law totals",totals)

if __name__=='__main__':
    main()
