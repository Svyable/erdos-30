#!/usr/bin/env python3
"""Exact replay of the #152 location-preserving four-point transport."""
from itertools import combinations, product

def require(ok, msg):
    if not ok:
        raise ValueError(msg)

def sidon(A, mod):
    sums=[(x+y)%mod for i,x in enumerate(A) for y in A[i:]]
    return len(sums)==len(set(sums))

def joint(A,S,D,h,m,skip=True):
    return {(a,b,c,d) for a,b,c,d in product(A,repeat=4)
            if (a+b+h-c-d)%m==0 and (a+b)%m in S
            and (a-c)%m in D and
            (not skip or ((a-c)%m!=0 and (a-c+h)%m!=0))}

def switched(A,S,D,h,m,skip=True):
    return {(a,c,d,b) for a,c,d,b in product(A,repeat=4)
            if (a-c+h-d+b)%m==0 and (a+b)%m in S
            and (a-c)%m in D and
            (not skip or ((a-c)%m!=0 and (a-c+h)%m!=0))}

def test():
    cases=positive=0
    for m in (5,7,13):
        for k in range(min(m,4)+1):
            for A in combinations(range(m),k):
                if not sidon(A,m): continue
                for h in range(m):
                    S={x for x in range(m) if (x+h)%3!=0}
                    D={x for x in range(m) if (x+2*h)%4!=0}
                    Q=joint(A,S,D,h,m)
                    R=switched(A,S,D,h,m)
                    require({(a,c,d,b) for a,b,c,d in Q}==R,"joint transport")
                    lags={(a-c)%m for a,c,d,b in R}
                    require(len(lags)==len(R)<=len(D),"spent lag twice")
                    positive+=bool(Q)
                    cases+=1
    require(positive>0,"vacuous")
    for a,b,c,d in product(range(2),repeat=4):
        require(a+b+c+a*c+b*d>=a*b+2*b*c+c*d+a*d,"stencil")
    A=(0,1,3);m=7;U=set(range(m))
    require(sidon(A,m),"control Sidon")
    Q=joint(A,U,U,0,m,False)
    require(len({(a-c)%m for a,b,c,d in Q})<len(Q),"diagonal control")
    A=(0,1,2);m=7
    require(not sidon(A,m),"control not Sidon")
    Q=joint(A,U,U,0,m)
    require(len({(a-c)%m for a,b,c,d in Q})<len(Q),"non-Sidon control")
    # Genuine nonzero h, and a common lag budget that is sensitive
    # to BOTH masks, not merely to their respective cardinalities.
    A=(0,1,4,6);m=13
    require(sidon(A,m),"second control Sidon")
    totals=[]
    for h in range(1,m):
        for x in range(m):
            for y in range(m):
                totals.append(len(joint(A,{x},{y},h,m)))
    require(set(totals)=={0,1},"mask sensitivity")
    print(f"PASS: {cases} joint budgets ({positive} nonempty), 16 stencils, diagonal/non-Sidon and location controls")
if __name__=="__main__":
    test()
