from itertools import combinations, product
from collections import Counter

def sidon(A):
    d=[y-x for x,y in combinations(A,2)]
    return len(d)==len(set(d))

def check(A,L,M,R):
    triples=list(product(L,M,R))
    P=len(triples)
    c=Counter(l+r-m for l,m,r in triples)
    assert not (set(c)&set(A))
    dl=Counter(x-y for x in L for y in L if x!=y)
    dm=Counter(x-y for x in M for y in M if x!=y)
    dr=Counter(x-y for x in R for y in R if x!=y)
    Q=sum(v*w*dm[u+t] for u,v in dl.items() for t,w in dr.items())
    cols=[(a,b) for a in triples for b in triples
          if a!=b and a[0]+a[2]-a[1]==b[0]+b[2]-b[1]]
    signatures=[(a[0]-b[0],a[2]-b[2]) for a,b in cols]
    assert len(signatures)==len(set(signatures))==Q
    assert set(signatures)=={(u,v) for u in dl for v in dr if u+v in dm}
    assert sum(v*v for v in c.values())==P+Q
    assert Q<=min(len(dl)*len(dr),len(dl)*len(dm),len(dr)*len(dm))
    assert P*P<=len(c)*(P+Q)
    if P:
        lo,hi=min(L)+min(R)-max(M),max(L)+max(R)-min(M)
        avail=hi-lo+1-sum(lo<=x<=hi for x in A)
        assert P*P<=avail*(P+Q)
    return P,Q,len(c)

def main():
    sets=splits=nonzero=sharp=0
    for N in range(1,14):
        for k in range(N+1):
            for A in combinations(range(N),k):
                if not sidon(A): continue
                sets+=1
                for i in range(1,k-1):
                    for j in range(i+1,k):
                        P,Q,V=check(A,A[:i],A[i:j],A[j:]);splits+=1
                        nonzero+=Q>0;sharp+=P*P==V*(P+Q)
    assert (sets,splits,nonzero,sharp)==(2036,3102,0,3102)
    print(sets,splits,nonzero,sharp)
    A=(0,1,100,103,1000,1002)
    assert sidon(A) and check(A,A[:2],A[2:4],A[4:])==(8,2,7)
    print("nonzero collision control: P=8 Q=2 forbidden=7")
    for A in [(8,11,16,23,26,32,42,45,54),(4,10,19,22,23,26,43,51,53)]:
        L=[x for x in A if x<=19];M=[x for x in A if 19<x<=38];R=[x for x in A if x>38]
        c=Counter(l+r-m for l,m,r in product(L,M,R))
        hits=sorted(set(c)&set(A))
        assert hits==([26,32,42] if A[0]==8 else [])
        print('control',A,'forbidden hits',hits)
    A=(4,10,19,22,23,26,43,51,53)
    L,M,R=A[:3],A[3:5],A[5:]
    hits=sorted({l+r-m for l,m,r in product(L,M,R)}&set(A))
    assert 22 in hits and 23 in hits
    print('same survivor after refined split: forbidden hits',hits)
if __name__=='__main__': main()
