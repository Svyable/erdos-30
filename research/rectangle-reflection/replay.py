"""Independent direct-Sidon and reflection controls."""
from itertools import combinations, combinations_with_replacement
from math import isqrt


def require(x):
    if not x:
        raise ValueError("Sidon rectangle replay failed")


def sidon(a):
    vals = [x+y for x,y in combinations_with_replacement(a,2)]
    return len(vals) == len(set(vals))


def ret(u,q):
    return max(0,u-max(0,q))


def verify(a,n):
    owner = {y-x:x for x in a for y in a if x!=y}
    require(len(owner)==len(a)*(len(a)-1))
    ds=set(owner)
    controls=0
    for t in range(1,n+1):
        if t in ds:
            continue
        dom = {h for h in ds if h+t in ds}
        ex = {h:owner[h]-owner[h+t]-t for h in dom}
        require(set(ex.values())==dom and all(ex[k]==h for h,k in ex.items()))
        for L in range(n+1):
            ps=set()
            base=total=0
            for h in dom:
                if h<=0:
                    continue
                q=owner[h]-owner[h+t]
                u=max(h-L,0)
                require(q!=0 and q!=t)
                base+=u
                total+=ret(u,q)+ret(u,t-q)
                if 0<q<t:
                    z=min(q,t-q)
                    require(0<2*z<t and z not in ps)
                    ps.add(z)
                require(owner[h+t]+t+(n-owner[h+t]-h)==n+t-h)
                controls+=1
            require(8*(base-total)<=t*t)
    return controls


sets=[]
for j in range(11):
    for a in combinations(range(10),j):
        if sidon(a):
            sets.append(a)
rows=sum(verify(a,9) for a in sets)
for Q in (10**4,10**6,10**8):
    h=isqrt(isqrt(Q**3))
    a=(0,h+1,Q,Q+h)
    require(sidon(a) and all(y-x!=1 for x,y in combinations(a,2)))
    u={y-x:x for x,y in combinations(a,2)}
    require(u[h]==Q and u[h+1]==0)
    require(u[h]-u[h+1]-1==Q-1 and Q-1>2*h)
    require(ret(h,Q)+ret(h,1-Q)==h)
# Signed input with positive aggregate autocorrelation. Signs do not force
# failure of the lag condition by themselves.
p=[1,-1,2,2]
require(sum(p)==4 and [sum(a*b for a,b in zip(p,p[d:])) for d in range(4)]==[10,1,0,2])
print(f"{len(sets)} actual Sidon sets, {rows} signed-pair/loss controls; three scalable escape controls.")
