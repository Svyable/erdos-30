from itertools import combinations
from collections import defaultdict

def ledgers(B,L,U):
    return {v-u: [(x,u,v) for x in B if x not in (u,v)
                  and L<=x+u and x+v<=U] for u,v in combinations(B,2)}

def run(n=12):
    sets=windows=singletons=compared=exceptions=overlaps=0
    for k in range(3,6):
        for B in combinations(range(n),k):
            ds=[b-a for a,b in combinations(B,2)]
            if len(set(ds))!=len(ds): continue
            sets+=1
            for L in range(2*n-1):
                for U in range(L,min(2*n-2,L+8)+1):
                    windows+=1
                    W=ledgers(B,L,U)
                    singles=[v[0] for v in W.values() if len(v)==1]
                    singletons+=len(singles)
                    reps={}
                    for x,u,v in sorted(singles): reps.setdefault(x,(x,u,v))
                    charges=set(); exc=0
                    for (x,u,v),(y,a,b) in combinations(reps.values(),2):
                        assert x<y
                        compared+=1
                        if x in (a,b) or y in (u,v):
                            exceptions+=1; exc+=1; continue
                        assert a<u and b<v
                        if u<b:
                            overlaps+=1
                            assert (x,u,b) in W[b-u] and (y,u,b) in W[b-u]
                            assert (u,x,y) in W[y-x] and (b,x,y) in W[y-x]
                            assert y-x not in charges
                            charges.add(y-x)
                    assert exc<=2*len(reps)
                    assert len(charges)<=sum(len(v)>=2 for v in W.values())
    print(dict(sets=sets,windows=windows,singletons=singletons,
          representative_pairs=compared,diagonal_exceptions=exceptions,
          positive_overlaps=overlaps))
    B=(0,1,20,22,25,29); W=ledgers(B,21,29)
    ds=[b-a for a,b in combinations(B,2)]
    assert len(set(ds))==len(ds)
    assert W[7]==[(0,22,29)] and W[5]==[(1,20,25)]
    assert W[3]==[(0,22,25),(1,22,25)]
    assert (22,0,1) in W[1] and (25,0,1) in W[1]
    print("positive-overlap fixture verified")


def joint_capacity(A,B,L,U,H):
    """Actual endpoint mask, bounded singleton triples, rectangle slots."""
    assert set(B)<=set(A)
    W=ledgers(B,L,U)
    F={U-L-(b-a) for a,b in combinations(A,2)
       if a not in B or b not in B}
    band=set(range(max(0,H-1)))
    T=[]
    for w in W.values():
        if len(w)!=1: continue
        x,u,v=w[0]
        if any(p<x<q and p not in (u,v) and q not in (u,v)
               and q-p<=H for p,q in combinations(B,2)):
            T.append((x,u,v))
    R={U-L-d for d,w in W.items() if len(w)>=2} & band
    slots={U-L-(v-u) for x,u,v in T}
    assert len(slots)==len(T)
    assert slots <= band-F
    assert R <= band-F
    assert not slots & R
    assert len(T)+len(R)<=len(band-F)
    return len(T),len(R),len(F & band),len(band-F)

def replay_joint(n=12):
    checks=0
    for k in range(3,6):
        for A in combinations(range(n),k):
            ds=[b-a for a,b in combinations(A,2)]
            if len(ds)!=len(set(ds)): continue
            for B in (A[:-1],A[1:]):
                for L in range(2*n-1):
                    for U in range(L,min(2*n-2,L+8)+1):
                        for H in (2,5,n):
                            joint_capacity(A,B,L,U,H)
                            checks+=1
    A=(0,1,3,8,12,18)
    ds=[b-a for a,b in combinations(A,2)]
    assert len(ds)==len(set(ds))
    fixture=joint_capacity(A,A[:-1],2,11,11)
    assert fixture==(2,2,1,9),fixture
    print("joint capacity:",checks,"checks; nonvacuous fixture",fixture)

if __name__=='__main__':
    run()
    replay_joint()

