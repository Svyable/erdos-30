from itertools import combinations
def sidon(values):
    if len(set(values)) != len(values): return False
    ds=[abs(x-y) for x,y in combinations(values,2)]
    return len(set(ds))==len(ds)
def masks(A):
    for k in range(len(A)+1):
        yield from combinations(A,k)
n=0;checks=0
for b,c,d in combinations(range(1,46),3):
    A=(0,b,c,d)
    if sum(A)%2 or not sidon(A): continue
    t=sum(A)//2
    X=tuple(t-a for a in A)
    if not all(sidon(A+(x,)) for x in X): continue
    n+=1
    for I in masks(tuple(range(4))):
        cap=(4,4,2,1,1)[len(I)]
        actual=-1
        for J in masks(tuple(range(4))):
            pred=len(set(I)&set(J))<=1 and all(not (set(range(4))-set(P))<=set(J) for P in combinations(I,2))
            got=sidon(tuple(X[i] for i in I)+tuple(A[j] for j in J))
            checks+=1
            if pred!=got: raise RuntimeError((A,I,J,pred,got))
            if got: actual=max(actual,len(J))
        if actual!=cap: raise RuntimeError((A,I,actual,cap))
print("quartets",n,"exact pair fixtures",checks)
if n!=4470: raise RuntimeError(n)
