from fractions import Fraction as Q
from itertools import combinations, product
from math import comb

def check(b,msg):
    if not b: raise RuntimeError(msg)

def diff(A):
    return {a-b for a in A for b in A if a!=b}

def masks(A,E):
    M=sorted(set(A)-set(E)); D=diff(E)
    edges=[(a,b,b-a) for a,b in combinations(M,2)]
    checked=0
    def go(start,selected):
        nonlocal checked
        if len(selected)>=2:
            r=len(selected); U=[x for a,b,d in selected for x in (a,b)]
            check(len(set(U))==2*r,'owner overlap')
            check(2*r<=len(M),'capacity')
            check(sum(d for a,b,d in selected)+r*(r-1)<=r*(M[-1]-M[0]),'rank span')
            checked+=1
        for j in range(start,len(edges)):
            d=edges[j][2]
            if all(d-e in D and d+e in D for a,b,e in selected):
                go(j+1,selected+[edges[j]])
    go(0,[])
    return checked

def upper():
    count=0; families=0
    for k in range(4,7):
        for tail in combinations(range(1,19),k-1):
            A=(0,)+tail
            if len(diff(A))!=k*(k-1): continue
            count+=1
            for j in range(2,k-1):
                for E in combinations(A,j): families+=masks(A,E)
    A=[0,2,5,14,18,24,25]
    check(len(diff(A))==42,'explicit witness Sidon')
    witness=masks(A,[0,2,5])
    check(witness>0,'nonvacuous masked witness')
    print('upper normalized rulers',count,'nontrivial masked families',families,'witness families',witness)

def singer(p):
    # Any monic irreducible cubic over F_p (no roots is sufficient).
    c=next(c for c in product(range(p),repeat=3)
           if all((x*x*x+c[2]*x*x+c[1]*x+c[0])%p for x in range(p)))
    zero=(0,0,0); one=(1,0,0)
    def mul(a,b):
        t=[0]*5
        for i,j in product(range(3),repeat=2): t[i+j]+=a[i]*b[j]
        for j in (4,3):
            for i in range(3): t[j-3+i]-=t[j]*c[i]
        return tuple(t[i]%p for i in range(3))
    def power(a,n):
        b=one
        while n:
            if n&1: b=mul(b,a)
            a=mul(a,a); n//=2
        return b
    n=p**3-1; m=n; factors=[]
    for j in range(2,n+1):
        if j*j>m: break
        if m%j==0:
            factors.append(j)
            while m%j==0:m//=j
    if m>1:factors.append(m)
    g=next(a for a in product(range(p),repeat=3) if a!=zero and all(power(a,n//f)!=one for f in factors))
    v=p*p+p+1; A=[]; a=one
    for i in range(v):
        b=power(a,p); d=power(a,p*p)
        if tuple((a[j]+b[j]+d[j])%p for j in range(3))==zero:A.append(i)
        a=mul(a,g)
    check(len(A)==p+1,'Singer count')
    check({(a-b)%v for a in A for b in A if a!=b}==set(range(1,v)),'Singer spectrum')
    return A,v

def lower():
    k0=10**15; delta=Q(1,10**13); eta=Q(1,10**5); b=Q(4,10**6)
    check(2*(delta+Q(3,2*k0))/eta<Q(3,10**8),'bad-gap budget')
    check(120*Q(3,10**8)<b,'bad-band budget')
    check(15*(eta+b+Q(1,k0))+b*(Q(1,2)+b)<Q(1,4000),'negative deviation')
    check(Q(6,2000)+Q(90,k0)<Q(1,300),'Lipschitz error')
    check(120*Q(13,75)<24,'four-bin gap')
    for p in [2,3,5,7,11,17,19,31]:
        A,v=singer(p); k=len(A)
        g=[(A[(i+1)%k]-A[i])%v for i in range(k)]
        check(sum(g)==v and len(set(g))==k,'cyclic gap rank')
        vals=[]; rmax=min(k-1,15)
        for r in range(1,rmax+1):
            z=[sum(g[(i+j)%k] for j in range(r)) for i in range(k)]
            vals.extend(z)
            check(len(vals)==len(set(vals)) and sum(vals)==v*r*(r+1)//2,'prefix union')
        if k>=16:
            # Discrete bin shifts reproduce the continuous-origin probability
            # exactly for integer-scaled positions (scale 6k, period 4k).
            for i in range(k):
                x=[0]
                for j in range(15): x.append(x[-1]+6*(g[(i+j)%k]-k))
                for a,bx in combinations(x,2):
                    dist=(a-bx)%(4*k); dist=min(dist,4*k-dist)
                    cnt=sum((a+s)%(4*k)//k==(bx+s)%(4*k)//k for s in range(4*k))
                    check(cnt==4*max(k-dist,0),'phase kernel')
                for s in range(4*k):
                    occ=[0]*4
                    for z in x: occ[(z+s)%(4*k)//k]+=1
                    check(sum(comb(n,2) for n in occ)>=24,'four bins')
        print('Singer replay',p,'k',k,'G',max(g),'bands',rmax)
    print('all exact constant inequalities verified')

if __name__=='__main__':
    upper();lower()
