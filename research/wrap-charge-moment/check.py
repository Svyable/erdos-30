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


from collections import Counter

def collision_checks():
    cases=0; nonflat=0
    for mask in range(1<<12):
        A=[x for x in range(12) if mask>>x&1]
        k=len(A); m=k*(k-1)+1
        if k<2 or max(A)-min(A)>=m: continue
        D={b-a for a,b in combinations(A,2)}
        if len(D)!=comb(k,2): continue
        B=D&{m-d for d in D}
        H=set(range(1,m))-(D|{m-d for d in D})
        R=Counter((b-a)%m for a in A for b in A if a!=b)
        require(len(B)==len(H),'balanced collision ledger')
        require(all(R[d]==int(d in D)+int(m-d in D) for d in range(1,m)),'residue counts')
        require(all(R[d]-1==int(d in B)-int(d in H) for d in range(1,m)),'exact group-ring charge')
        w=lambda d: (d*d+7*d)%13-6
        require(sum(w(d)*(R[d]-1) for d in range(1,m))==sum(map(w,B))-sum(map(w,H)),'signed weight')
        cases+=1; nonflat+=bool(B)
    require({1,3,4}&{6,4,3}=={3,4},'nonflat control')
    print('integer Sidon collision ledgers',cases,'nonzero collision ledgers',nonflat)

def window_ensemble(m,A,h):
    A=set(A)
    X=sum(x in A for x in range(h))
    s1=s2=s3=z=0
    for t in range(m):
        z+=X==0
        s1+=X
        s2+=X*(X-1)
        s3+=X*(X-1)*(X-2)
        require((1-X)*(X-3)*(X-4)<=12*int(X==0),'cubic minorant')
        X+=int((t+h)%m in A)-int(t in A)
    require(s1==len(A)*h and s2==h*(h-1),'perfect shift first two moments')
    low=12*m-12*s1+5*s2-s3
    require(low<=12*z,'aggregate cubic')
    return z,s3,low

def construction_checks():
    total=cert=blind=0
    for p in (3,5,7,11,17,23,31,43,61,83):
        m,A,pol=singer(p); k=len(A)
        h=min(m-1,19*k//10)
        units=[u for u in range(1,m) if gcd(u,m)==1]
        if p>23:
            units=units[::max(1,len(units)//32)][:32]
        cnt=positive=0
        for u in units:
            B={u*a%m for a in A}
            z,s3,low=window_ensemble(m,B,h)
            if low>0:
                require(z>0,'certified empty window')
                positive+=1
            if z>0 and low<=0:blind+=1
            cnt+=1
        total+=cnt;cert+=positive
        print('p',p,'width',h,'dilates',cnt,'positive cubic certificates',positive)
    print('Singer dilates checked',total,'certified empty by cubic',cert,'actual empty but certificate inconclusive',blind)

def main():
    collision_checks()
    construction_checks()
    from fractions import Fraction as F
    require(F(928,1000)**2*(1+F(2,64))<F(8,9),'collision margin')
    require(12-12*F(191,100)+5*F(36,10)-7>0,'moment margin')
    # Boundary controls: cubic roots 1,3,4 are exact; at 2 the lower bound is negative.
    require(all((1-x)*(x-3)*(x-4)<=12*(x==0) for x in range(500)),'polynomial')
    print('exact finite controls pass')
if __name__=='__main__': main()
