from itertools import product, combinations
from math import gcd, comb, isqrt

def require(b,msg):
    if not b: raise AssertionError(msg)

def prime_factors(n):
    out=[]; d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0: n//=d
        d+=1
    if n>1: out.append(n)
    return out

def multiply(a,b,p,pol):
    c=[0]*5
    for i in range(3):
        for j in range(3): c[i+j]+=a[i]*b[j]
    for i in (4,3):
        for j in range(3): c[i-3+j]-=c[i]*pol[j]
    return tuple(t%p for t in c[:3])

def power(a,n,p,pol):
    b=(1,0,0)
    while n:
        if n&1: b=multiply(a,b,p,pol)
        a=multiply(a,a,p,pol);n//=2
    return b

def scalar(a):return a[0]!=0 and a[1:]==(0,0)

def singer(p):
    m=p*p+p+1; fac=prime_factors(m); x=(0,1,0)
    for c,b,a in product(range(p),repeat=3):
        if c==0 or any((t**3+a*t*t+b*t+c)%p==0 for t in range(p)):continue
        pol=(c,b,a)
        if not scalar(power(x,m,p,pol)) or any(scalar(power(x,m//r,p,pol)) for r in fac):continue
        z=(1,0,0); D=[]
        for i in range(m):
            if (3*z[0]-a*z[1]+(a*a-2*b)*z[2])%p==0: D.append(i)
            z=((-c*z[2])%p,(z[0]-b*z[2])%p,(z[1]-a*z[2])%p)
        require(len(D)==p+1,'trace size')
        require({(v-u)%m for u in D for v in D if u!=v}==set(range(1,m)), 'perfect difference')
        return m,D,pol
    raise AssertionError('no primitive projective generator')

def best_cut(p):
    m,A,pol=singer(p); k=len(A); best=None
    for u in range(1,m):
        if gcd(u,m)!=1: continue
        B=sorted(u*a%m for a in A)
        gaps=[B[i+1]-B[i] for i in range(k-1)]+[B[0]+m-B[-1]]
        require(len(set(gaps))==k and sum(gaps)==m,'cyclic gap ranks')
        G=max(gaps)
        require(2*m+k*(k-1)<=2*k*G,'largest-gap bound')
        if best is None or G>best[0]:
            j=gaps.index(G); shift=B[(j+1)%k]; best=G,u,shift,B
    G,u,shift,B=best; C=sorted((b-shift)%m for b in B);N=m-G+1
    d={b-a for a,b in combinations(C,2)}
    require(len(d)==comb(k,2) and C[0]==0 and C[-1]==N-1,'integer cut')
    require(set(range(1,G))<=d,'short modular coverage')
    return p,m,G,N,k,u,shift,pol,C

def main():
    # Red control: an integer Sidon set with no modular perfect coverage.
    require(2 not in {b-a for a,b in combinations([0,1,4],2)},'null')
    for p in (3,5,7,11,17,23,31,43,61,83,101,127,173):
        p,m,G,N,k,u,shift,pol,C=best_cut(p)
        n=100*k-isqrt(10000*N)-1
        require(n>=0 and (100*k-n)**2>10000*N,'certified excess')
        print(f'p={p} m={m} gap={G} N={N} k={k} dilation={u} shift={shift} poly={pol} excess>{n//100}.{n%100:02d}')
    print('exact perfect difference, distinct-gap, compression and short-cover checks passed')
if __name__=='__main__': main()
