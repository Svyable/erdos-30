"""Exact finite controls for the endpoint ledger and degree-five minorant."""
from itertools import combinations
from fractions import Fraction
from math import comb, gcd, prod
from pathlib import Path
import sys

# Reuse the audited finite Singer generator on the stacked parent.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'wrap-charge-moment'))
from check import singer

def require(ok, label):
    if not ok:
        raise AssertionError(label)

def local(A, n, m, T, w):
    pairs = list(combinations(A, 2))
    D = {b-a for a,b in pairs}
    charge = lambda d: int(d in D)+int(m-d in D)-1
    L = [a for a in A if a <= T-(m-n)]
    R = [b for b in A if b >= n-(T-(m-n))]
    wraps = [(a,b) for a,b in pairs if 1 <= m-(b-a) <= T]
    ep = [(a,b) for a in L for b in R if 1 <= m-n+a+n-b <= T]
    holes = [d for d in range(1,T+1) if d not in D]
    require(wraps == ep, 'exact endpoint owner pairs')
    lhs = sum(w(d)*charge(d) for d in range(1,T+1))
    rhs = sum(w(m-n+a+n-b) for a,b in ep)-sum(map(w,holes))
    require(lhs == rhs, 'weighted endpoint charge')
    if T < m-n:
        require(not wraps and lhs == -sum(map(w,holes)), 'before gap')
    return len(wraps)

def geometry_checks():
    cases=owners=folds=0
    for mask in range(1<<12):
        A=[a for a in range(12) if mask>>a&1]
        D={b-a for a,b in combinations(A,2)}
        if len(D)!=comb(len(A),2):
            continue
        n=11
        for m in {12,13,19,23,max(12,len(A)*(len(A)-1)+1)}:
            w=lambda d: (d*d+3*d)%17-8
            for T in range(m):
                owners+=local(A,n,m,T,w)
                cases+=1
            if m%2:
                T=(m-1)//2
                v=lambda d: (min(d,m-d)**2+7)%13-6
                chi=lambda d:int(d in D)+int(m-d in D)-1
                require(sum(v(d)*chi(d) for d in range(1,m))==
                        2*sum(v(d)*chi(d) for d in range(1,T+1)), 'odd fold')
                folds+=1
    # Non-Sidon control: reflected supply counts multiple owners of lag 1.
    A=[0,1,2];m=5;T=4
    D={b-a for a,b in combinations(A,2)}
    lhs=sum(int(d in D)+int(m-d in D)-1 for d in range(1,T+1))
    rhs=sum(1<=m-b+a<=T for a,b in combinations(A,2))-sum(d not in D for d in range(1,T+1))
    require(lhs!=rhs, 'Sidon assumption is load-bearing')
    print('local cutoff checks',cases,'endpoint owner incidences',owners,'odd fold checks',folds)

def falling(x,r):
    return prod(x-j for j in range(r))

def polynomial(x):
    return (1-x)*(x-3)*(x-4)*(x-7)*(x-8)

def expansion(x):
    return 672-672*x+306*falling(x,2)-82*falling(x,3)+13*falling(x,4)-falling(x,5)

def ensemble(m,A,h):
    A=set(A)
    X=sum(x in A for x in range(h))
    sums=[0]*6
    empty=0
    for t in range(m):
        empty+=X==0
        for r in range(6):
            sums[r]+=falling(X,r)
        require(polynomial(X)==expansion(X)<=672*int(X==0),'minorant')
        X+=int((t+h)%m in A)-int(t in A)
    require(sums[1]==len(A)*h and sums[2]==h*(h-1),'PDS moments')
    budget=672*sums[0]-672*sums[1]+306*sums[2]-82*sums[3]+13*sums[4]-sums[5]
    require(budget<=672*empty,'aggregate quintic')
    if budget>0:
        require(empty>0,'certificate')
    return empty,budget

def moment_checks():
    for x in range(1000):
        require(polynomial(x)==expansion(x)<=672*int(x==0),'integer polynomial')
    Q=Fraction
    require(672-672*Q(3001,1000)+306*Q(8999,1000)-82*Q(2701,100)+13*Q(8099,100)-Q(24301,100)>=Q(672,200),'robust moment margin')
    # Exact no-empty law at mean 3, factorial second moment 9:
    # Support 1,3,5, with weights 3/8,1/4,3/8.
    law={1:Q(3,8),3:Q(1,4),5:Q(3,8)}
    require(sum(law.values())==1 and sum(p*x for x,p in law.items())==3
            and sum(p*falling(x,2) for x,p in law.items())==9,'two moments alone insufficient')
    cases=cert=blind=none=0
    for p in (3,5,7,11,17,23,31,43,61,83):
        m,A,_=singer(p);k=len(A);h=min(3*k,m-1)
        units=[u for u in range(1,m) if gcd(u,m)==1]
        if p>23:
            units=units[::max(1,len(units)//32)][:32]
        pc=0
        for u in units:
            E,B=ensemble(m,{u*a%m for a in A},h)
            cert+=B>0;pc+=B>0;cases+=1
            blind+=E>0 and B<=0
            none+=E==0
        print('p',p,'width',h,'dilates',len(units),'quintic certificates',pc)
    print('Singer dilates',cases,'certified',cert,'empty but inconclusive',blind,'no empty window',none)

if __name__=='__main__':
    geometry_checks()
    moment_checks()
    print('exact controls pass')
