from itertools import combinations, chain
from functools import lru_cache


def pairs(A):
    return combinations(sorted(A), 2)


def sidon(A):
    ds = [b-a for a,b in pairs(A)]
    return len(ds) == len(set(ds))


def mult(S,W,p):
    x,y = p
    return sum(s <= x and y <= s+W for s in S)


def candidates(U,E,S,W):
    spent = {b-a for a,b in pairs(E)}
    C = {d:[] for d in range(1,W+1) if d not in spent}
    for p in pairs(U):
        d = p[1]-p[0]
        if d in C and not set(p) <= E and sidon(E | set(p)):
            w = mult(S,W,p)
            if w:
                C[d].append((p,w))
    return C


def budget(U,E,S,W):
    C = candidates(U,E,S,W)
    v = {d:max([w for p,w in L]+[0]) for d,L in C.items()}
    joint = {}
    for d,e in combinations(C,2):
        joint[d,e] = max([v[d],v[e]] + [w+z for p,w in C[d] for q,z in C[e]
                            if sidon(E | set(p) | set(q))])
    @lru_cache(None)
    def best(D):
        if len(D)<2:
            return 0,()
        d,*tail=D
        ans=best(tuple(tail))
        for e in tail:
            s,m=best(tuple(x for x in tail if x!=e))
            t=s+v[d]+v[e]-joint[d,e]
            if t>ans[0]:
                ans=t,((d,e),)+m
        return ans
    saving,matching=best(tuple(C))
    return sum(v.values()),saving,matching,v,joint,C


def extensions(U,E):
    unknown=sorted(U-E)
    for mask in range(1<<len(unknown)):
        A=E | {x for i,x in enumerate(unknown) if mask>>i&1}
        if sidon(A):
            yield A


def value(A,E,S,W):
    return sum(mult(S,W,p) for p in pairs(A)
               if not set(p)<=E and p[1]-p[0]<=W)


def require(ok):
    if not ok:
        raise AssertionError('certificate failed')


def run():
    cases=extensions_checked=strict=0
    for N in range(1,10):
        U=set(range(N+1))
        for E in extensions(U,{0,N}):
            for W in range(N+1):
                for S in [E,{e-W for e in E}]:
                    B,saving,matching,v,joint,C=budget(U,E,S,W)
                    require(0<=saving<=B)
                    for A in extensions(U,E):
                        require(value(A,E,S,W)<=B-saving)
                        extensions_checked+=1
                    cases+=1;strict+=saving>0
    print('cases',cases,'extensions checked',extensions_checked,'strict pair savings',strict)
    U=set(range(10)); E={0,1,9}; S=E; W=5
    B,saving,matching,v,joint,C=budget(U,E,S,W)
    opt=max(value(A,E,S,W) for A in extensions(U,E))
    require((B,saving,opt)==(6,2,3))
    require(matching==((2,3),(4,5)))
    require(v=={2:2,3:2,4:1,5:1})
    require((joint[2,3],joint[4,5])==(3,1))
    print('fixed-anchor witness:', B,B-saving,opt,matching)
    U=set(range(15)); E={0,14}; S={0,1,2,3,7}; W=7
    B,saving,matching,v,joint,C=budget(U,E,S,W)
    opt=max(value(A,E,S,W) for A in extensions(U,E))
    require((B,saving,opt)==(20,6,13))
    print('arbitrary-anchor witness:',B,B-saving,opt,matching)
    P=[(0,100),(1,1000),(10,10000),(11,100000)]
    require(len({b-a for a,b in P})==4)
    for Q in combinations(P,3):
        require(sidon(set(chain.from_iterable(Q))))
    require(not sidon(set(chain.from_iterable(P))))
    print('four-owner obstruction: all four triples pass, full union fails')
    require(budget({0,1},{0},{0},1)[:2]==(1,0))
    require(budget({0,1},{0},{0},0)[:2]==(0,0))
    require(budget({0,1},{0},set(),1)[:2]==(0,0))
    print('boundary and null controls pass')


if __name__=='__main__':
    run()
