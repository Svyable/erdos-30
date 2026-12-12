"""Exact computation: Joint-2 middle budget on actual Sidon sets.

For Bose-Chowla and greedy Sidon sets A in [0,N], split L/M/R by
endpoint windows of width X, threshold H ~ N^(3/4) (short-distance
scale). Compute endpoint spend e=|d(L) cap [1,H]|+|d(R) cap [1,H]|,
middle-touching short pairs q, slack=H-e-q, and verify e+q<=H and
slack = missing lags + L-R cross lags <=H. Evidence only; no
coefficient/delta claimed.
"""
import json, math

def bose_chowla(p):
    # GF(p^2)=F_p[x]/(x^2+ax+b) irreducible; theta primitive; A={log_theta(theta+i)}
    for a in range(p):
        for b in range(1,p):
            if all((x*x+a*x+b)%p for x in range(p)): break
        else: continue
        break
    def mul(u,v): return ((u[0]*v[0]-u[1]*v[1]*b)%p,(u[0]*v[1]+u[1]*v[0]-u[1]*v[1]*a)%p)
    M=p*p-1
    # factor M, find primitive
    fac=[];m=M;d=2
    while d*d<=m:
        if m%d==0:
            fac.append(d)
            while m%d==0:m//=d
        d+=1
    if m>1:fac.append(m)
    def pw(u,e):
        r=(1,0)
        while e:
            if e&1:r=mul(r,u)
            u=mul(u,u);e>>=1
        return r
    theta=None
    for x in range(p):
        for y in range(p):
            u=(x,y)
            if u==(0,0):continue
            if all(pw(u,M//q)!=(1,0) for q in fac):theta=u;break
        if theta:break
    log={};cur=(1,0)
    for e in range(M):
        log[cur]=e;cur=mul(cur,theta)
    A=sorted(log[((theta[0]+i)%p,theta[1])] for i in range(p))
    return A

def greedy(m):
    A=[]; diffs=set()
    x=0
    while len(A)<m:
        if all((x-a) not in diffs for a in A):
            for a in A: diffs.add(x-a)
            A.append(x)
        x+=1
    return A

def check(A,label,scale=0.75):
    diffs=[b-a for a in A for b in A if b>a]; assert len(diffs)==len(set(diffs)), label
    N=max(A); H=int(round(N**scale)); X=int(round(N**0.75/2))
    L=[a for a in A if a<=X]; R=[a for a in A if a>=N-X]
    Lset,Rset=set(L),set(R); M=[a for a in A if a not in Lset and a not in Rset]
    Mset=set(M)
    def short(S): return {y-x for x in S for y in S if 0<y-x<=H}
    e=len(short(L))+len(short(R))
    q=sum(1 for x in A for y in A if 0<y-x<=H and (x in Mset or y in Mset))
    realized={y-x for x in A for y in A if 0<y-x<=H}
    cross={y-x for x in L for y in R if 0<y-x<=H}
    slack=H-e-q
    assert e+q<=H, (label,e,q,H)
    assert slack==(H-len(realized))+len(cross), (label,slack,H-len(realized),len(cross))
    return dict(label=label,m=len(A),N=N,H=H,X=X,L=len(L),M=len(M),R=len(R),
                e=e,q=q,slack=slack,e_over_H=round(e/H,4),q_over_H=round(q/H,4),
                slack_over_H=round(slack/H,4),missing=H-len(realized),cross=len(cross))

rows=[check(bose_chowla(p),f"bose-chowla p={p}") for p in (31,61,101,199)]
rows+=[check(greedy(m),f"greedy m={m}") for m in (30,50,80)]
rows+=[check(bose_chowla(p),f"bose-chowla p={p} H=sqrtN",0.5) for p in (101,199)]
for r in rows: print(r)
print(json.dumps(rows,indent=1))
