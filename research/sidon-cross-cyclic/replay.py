"""Independent exact checks; no claims from extrapolating finite samples."""
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "sidon-two-sided"))
from replay import singer


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def differences(A):
    return {a-b for a in A for b in A if a != b}


def masks(A, M):
    E = set(A)-set(M)
    D = differences(E)
    lo, hi = min(M), max(M)
    edges = [(b,a,b-a) for a,b in combinations(A,2) if a in M or b in M]
    tested = mixed = 0

    def go(start, selected):
        nonlocal tested, mixed
        if len(selected) >= 2:
            I = [(u,v,d) for u,v,d in selected if u in M and v in M]
            C = [(u,v,d) for u,v,d in selected if (u in M) != (v in M)]
            check(len(I)+len(C) == len(selected), "owner partition")
            endpoints = [u if u in E else v for u,v,d in C]
            check(len(set(endpoints)) == len(C), "cross endpoint reuse")
            U = {u for u,v,d in I}
            V = {v for u,v,d in I}
            c = len(U-V)
            check(c == len(V-U), "internal endpoint balance")
            r = len(selected)
            check(r+c <= len(M)+len(E), "bilateral cardinality")
            check(sum(d for u,v,d in selected)+c*(c-1) <=
                  c*(hi-lo)+sum(max(hi-e,e-lo) for e in E), "bilateral weight")
            tested += 1
            mixed += bool(I and C)
        for j in range(start,len(edges)):
            if all(edges[j][2]-d in D for u,v,d in selected):
                go(j+1,selected+[edges[j]])
    go(0,[])
    return tested,mixed


def upper():
    nr=cases=mixed=0
    for k in range(4,7):
        for tail in combinations(range(1,19),k-1):
            A=(0,)+tail
            if len(differences(A))!=k*(k-1):
                continue
            nr+=1
            for l in range(k-1):
                for r in range(l+2,k+1):
                    if l==0 and r==k:
                        continue
                    t,m=masks(A,A[l:r])
                    cases+=t
                    mixed+=m
    A=(0,1,4,9,11)
    check(len(differences(A))==20, "mixed control Sidon")
    t,m=masks(A,(1,4))
    check(m>0, "nonvacuous mixed control")
    print("upper normalized rulers",nr,"masked families",cases,"mixed families",mixed)


def lower():
    bands=prefixes=lowtests=ensembles=0
    for p in (2,3,5,7,11,17,19,31):
        A,v=singer(p)
        k=len(A)
        def mark(i):
            return A[i%k]+(i//k)*v
        g=[mark(i+1)-mark(i) for i in range(k)]
        rmax=min(15,k-1)
        Z=[]
        for r in range(1,rmax+1):
            vals=[mark(i+r)-mark(i) for i in range(k)]
            Z.extend(vals)
            check(len(Z)==r*k and len(set(Z))==r*k,"prefix unique ranks")
            check(sum(Z)==r*(r+1)*v//2,"prefix sum")
            for m in range(0,k+1):
                check(sum(x<m for x in Z)<=r*sum(x<m for x in g),"linear bad-count")
                lowtests+=1
            bands+=1
            prefixes+=1
        if k>=16:
            for j in (2,4):
                actual=sum((mark(i+b)-mark(i+a)-(b-a)*k)**j
                           for i in range(k) for a,b in combinations(range(16),2))
                expected=sum((16-r)*sum((mark(i+r)-mark(i)-r*k)**j
                                       for i in range(k)) for r in range(1,16))
                check(actual==expected,"ensemble band assembly")
                ensembles+=1
            b2=[sum((mark(i+r)-mark(i)-r*k)**2 for i in range(k)) for r in range(1,16)]
            b4=[sum((mark(i+r)-mark(i)-r*k)**4 for i in range(k)) for r in range(1,16)]
            check(not (all(400*x>=33*k**3 for x in b2) and
                       all(12000*x<=151*k**5 for x in b4)), "finite band obstruction")
        if k%2==0:
            I=range(-k//2,k//2)
            check(12*sum(x*x for x in I)==k**3+2*k,"ideal square")
            check(240*sum(x**4 for x in I)==3*k**5+20*k**3-8*k,"ideal fourth")
    check(99**2>64*151,"scalar moment contradiction")
    check(15*10**16<=10**20 and 31*10**12<=10**16,"prefix constants")
    check(608==3*32+2*256 and 180224==3*16384+2*65536,"test constants")
    check(400*10**12>12*33*10**12+12*400*608,"second slack")
    check(12000*180224*240<10**12*(240*151-12000*3-12000*20//2000),"fourth slack")
    print("lower Singer controls 8; bands",bands,"prefixes",prefixes,"low-count checks",lowtests,
          "ensemble identities",ensembles,"exact constants PASS")


if __name__=="__main__":
    upper()
    lower()
