"""Exact owner-circuit controls. No finite regression is a theorem premise."""
from itertools import combinations, combinations_with_replacement
from functools import lru_cache

def require(ok, detail):
    if not ok: raise RuntimeError(detail)

def subsets(S):
    S=tuple(S)
    for k in range(len(S)+1):
        for T in combinations(S,k): yield frozenset(T)

def marks(E,P,J):
    return frozenset(E).union(*(P[i] for i in J))

@lru_cache(None)
def witnesses(A):
    by_sum={}
    ans=[]
    for x,y in combinations_with_replacement(sorted(A),2):
        for z,t in by_sum.get(x+y,()):
            ans.append(frozenset((x,y,z,t)))
        by_sum.setdefault(x+y,[]).append((x,y))
    return tuple(ans)

def sidon(A): return not witnesses(A)

def circuits(E,P,J):
    return tuple(C for C in subsets(J) if not sidon(marks(E,P,C))
        and all(sidon(marks(E,P,C-{i})) for i in C))

def main():
    P=[{0,100},{1,1000},{10,10000},{11,100000}]
    J=frozenset(range(4))
    require(circuits(set(),P,J)==(J,),"rank-four control")
    require(len({max(p)-min(p) for p in P})==4,"distinct lags")
    # Include an invalid mandatory base: the empty obstruction cannot be hit.
    require(circuits({0,1,2},P,J)==(frozenset(),),"empty circuit")
    cases=repairs=private=packings=0
    pairs=list(map(frozenset,combinations(range(6),2)))
    for n in range(5):
        for P in combinations(pairs,n):
            J=frozenset(range(n))
            for E in (frozenset(),frozenset({0}),frozenset({0,5})):
                C=circuits(E,P,J)
                cases+=1
                for A in C:
                    require(len(A)<=4,"rank")
                    for W in witnesses(marks(E,P,A)):
                        require(len(A)<=len(W-E),"base-aware rank")
                        for i in A:
                            require(any(z not in E and z in P[i] and
                                        all(z not in P[j] for j in A-{i})
                                        for z in W),"private witness")
                            private+=1
                        if len(A)==4:
                            require(len(W)==4 and not W&E and
                                all(sum(z in P[i] for i in A)==1 for z in W),
                                "rank-four private cover")
                for D in subsets(J):
                    h=sidon(marks(E,P,J-D))
                    require(h==all(A&D for A in C),"repair")
                    repairs+=1
                    if h:
                        w={i:2*i+1 for i in J}
                        # Test all single and pair disjoint packing certificates.
                        for k in (1,2):
                            for F in combinations(C,k):
                                if k==2 and F[0]&F[1]: continue
                                require(all(F),"empty circuit cannot be repaired")
                                require(sum(min(w[i] for i in A) for A in F)
                                        <=sum(w[i] for i in D),"priced packing")
                                packings+=1
    print(f"PASS {cases} owner maps; {repairs} exact repair checks; {private} private-witness checks; {packings} disjoint price certificates")
    print("PASS rank-four distinct-lag falsifier, bad-base boundary")
if __name__=="__main__": main()

