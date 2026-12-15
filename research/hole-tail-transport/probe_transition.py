from itertools import combinations_with_replacement
from math import isqrt

def check(v,msg):
    if not v: raise RuntimeError(msg)

def ruzsa(p):
    g=next(g for g in range(2,p) if len({pow(g,i,p) for i in range(p-1)})==p-1)
    A=sorted(i+(p-1)*((i-pow(g,i,p))%p) for i in range(p-1))
    return [a-A[0] for a in A]

def bose(p):
    q=p*p-1
    n=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c+n*b*d)%p,(a*d+b*c)%p)
    def power(x,k):
        y=(1,0)
        while k:
            if k%2: y=mul(x,y)
            x=mul(x,x);k//=2
        return y
    fac=[];m=q;j=2
    while j*j<=m:
        if m%j==0:
            fac.append(j)
            while m%j==0:m//=j
        j+=1
    if m>1:fac.append(m)
    g=next((a,b) for b in range(1,p) for a in range(p) if all(power((a,b),q//r)!=(1,0) for r in fac))
    A=[];z=(1,0)
    for i in range(q):
        if z[1]==1:A.append(i)
        z=mul(z,g)
    check(len(A)==p,'Bose count')
    return [a-A[0] for a in A]

def analyze(A):
    M=max(A);N=M+1; W=isqrt(isqrt(N**3))
    D={a-b for a in A for b in A}
    S={a+b:(a,b) for a,b in combinations_with_replacement(A,2)}
    check(len(S)==len(A)*(len(A)+1)//2,'not Sidon')
    missing={d for d in range(1,W+1) if d not in D}; raw=sum(missing)
    vals={}
    for x in range(M-W,M+1):
        if x in A:continue
        rows={a:S[a+x] for a in A if a+x in S}
        C=set(z for c,d in rows.values() for z in (c,d));P=set(rows)
        check(len(C)==sum(1 if c==d else 2 for c,d in rows.values()),'duplicate')
        w=lambda z:max(z-x,0)
        K=sum(min(max(x-c,0),w(d))+min(max(x-d,0),w(c)) for c,d in rows.values())
        O=sum(w(z) for z in C-P); Pmass=sum(w(z) for z in P-C)
        diag=sum(w(c) for c,d in rows.values() if c==d)
        check(Pmass+K==O+diag,'zero cut exact identity')
        vals[x]=(max(O-K,0),Pmass)
    locs=[]; nets=[]; prots=[]
    for t in sorted(missing):
        B=[b for b in A if M-W<=b+t<=M]; loc=[]; net=0;prot=0
        for b in B:
            x=b+t;v,u=vals[x];net+=v;prot+=u
            loc.extend(a-x for a in A if a>x and a-x in missing)
        check(len(set(loc))==len(loc),'repeated owner')
        loc=sum(loc);check(net<=prot<=loc<=raw,'budget')
        locs.append(loc);nets.append(net);prots.append(prot)
    return N,W,len(missing),raw,max(locs,default=0),max(nets,default=0),max(prots,default=0)
if __name__ == "__main__":
    print("family p k N W missing raw max_loc max_net max_prot loc/raw net/raw")
    for p in (17,31,61,127,251):
        for name,fn in [('Ruzsa',ruzsa),('Bose',bose)]:
            A=fn(p);N,W,m,raw,loc,net,prot=analyze(A)
            print(name,p,len(A),N,W,m,raw,loc,net,prot,round(loc/raw,4) if raw else 0,round(net/raw,4) if raw else 0,flush=True)
