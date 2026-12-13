"""Exact finite controls; checks remain active under python -O."""
from itertools import combinations, product
from random import Random


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def diffs(A):
    return {a-b for a in A for b in A if a != b}


def chain_test(A, E):
    M = sorted(set(A)-set(E))
    D = diffs(E)
    edges = [(a,b,b-a) for a,b in combinations(M,2)]
    tested = chains = 0
    def go(start, selected):
        nonlocal tested, chains
        if len(selected)>=2:
            r = len(selected)
            U = [b for a,b,d in selected]
            V = [a for a,b,d in selected]
            check(len(set(U))==len(set(V))==r, "repeated same-role owner")
            U0,V0 = set(U)-set(V),set(V)-set(U)
            c = len(U0)
            s = sum(d for a,b,d in selected)
            check(c==len(V0) and s==sum(U0)-sum(V0), "cancellation")
            check(r+c<=len(M), "middle capacity")
            W=M[-1]-M[0]
            check(s+c*(c-1)<=c*W and s+r*(r-1)<=r*W, "span")
            tested+=1
            chains+=c<r
        for i in range(start,len(edges)):
            d=edges[i][2]
            if all(d-e in D for a,b,e in selected):
                go(i+1,selected+[edges[i]])
    go(0,[])
    return tested,chains


def chains():
    count=total=chain_count=0
    for k in (4,5,6):
        for tail in combinations(range(1,22),k-1):
            A=(0,)+tail
            if len(diffs(A)) != k*(k-1): continue
            count+=1
            for j in range(2,k-1):
                for E in combinations(A,j):
                    t,c=chain_test(A,E)
                    total+=t;chain_count+=c
    A=[0,2,20,23,28]
    check(len(diffs(A))==20, "sharp control Sidon")
    check(chain_test(A,[0,2])==(1,1), "chain control")
    print("rulers",count,"masked families",total,"genuine chains",chain_count,"sharp control PASS")


def rank_tests():
    ntests=0
    for n in range(7):
        for X in combinations(range(10),n):
            for m in range(0,12):
                b=sum(x<m for x in X);g=n-b
                if X:
                    G=max(X)
                    check(b*(G-m+1-n)+b*(b+1)//2 <= n*G-n*(n-1)//2-sum(X), "outlier penalty")
                for f,L,H in [(lambda x: min(max(x,0),8),1,8),
                              (lambda x:max(6-abs(x-3),0),1,6),
                              (lambda x: min(abs(x-5),6),1,6),
                              (lambda x: min(abs(x-5),6)**2,12,36)]:
                    R=lambda j:sum(f(m+i) for i in range(j))
                    slack=sum(X)-g*m-g*(g-1)//2
                    check(abs(sum(map(f,X))-R(n))<=L*slack+b*H, "rank test")
                    ntests+=1
    print("rank tests",ntests)


def moments(xs):
    d=[a-b for a,b in combinations(xs,2)]
    p2=sum(z*z for z in d);p4=sum(z**4 for z in d)
    n=len(xs);m=[sum(x**j for x in xs) for j in range(1,5)]
    check(p2==n*m[1]-m[0]**2, "second identity")
    check(p4==n*m[3]-4*m[0]*m[2]+3*m[1]**2, "fourth identity")
    if n==16: check(p2*p2<=64*p4,"16-point moment")
    return p2,p4


def moment_tests():
    for xs in product(range(-1,2), repeat=6):
        moments(xs)
    rng=Random(30);sample_count=0
    for _ in range(500):
        ss=[[rng.randrange(-30,31) for _ in range(16)] for _ in range(9)]
        P=[moments(xs) for xs in ss]
        check(sum(a for a,b in P)**2 <= 64*len(P)*sum(b for a,b in P), "ensemble")
        sample_count+=len(P)
    a,b=moments([0]*8+[1]*8)
    check(a*a==64*b,"sharpness")
    check(99**2>64*151,"scalar gap")
    print("moment samples",sample_count,"plus 729 short lists; sharpness PASS")


if __name__=="__main__":
    chains();rank_tests();moment_tests()
