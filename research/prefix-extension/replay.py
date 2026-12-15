"""Exact replay for the finite separated-prefix extension theorem."""
from itertools import combinations

def diffs(A):
    return [b-a for a,b in combinations(A,2)]

def sidon(A):
    d=diffs(A)
    return len(d)==len(set(d))

def run():
    S=[[i+1 for i in range(8) if mask>>i&1] for mask in range(256)]
    S=[A for A in S if sidon(A)]
    cases=deleted=wall=0
    for A in S:
        for B in S:
            D=diffs(A)
            C=B[:]
            for d in D:
                b=next((x for x in C if x+d in C),None)
                if b is not None:
                    C.remove(b)
            T=[24+c for c in C]
            assert all(8<x<=32 for x in T)
            assert sidon(A+T)
            assert len(A)+len(B)<=len(A+T)+len(D)
            unc=not sidon(A+[24+c for c in B])
            assert unc==bool(set(D)&set(diffs(B)))
            cases+=1; deleted+=len(B)-len(C); wall+=unc
    assert (len(S),cases,deleted,wall)==(91,8281,6273,4760)
    print(f'{cases} exact separated-union/deletion cases, {wall} translation-only collisions, {deleted} deletions')
if __name__=='__main__':
    run()
