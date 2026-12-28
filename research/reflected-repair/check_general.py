from itertools import combinations_with_replacement
def sidon(A):
    return len(set(A))==len(A) and len({x+y for x,y in combinations_with_replacement(A,2)})==len(A)*(len(A)+1)//2
tests=0
for K in range(1,9):
    x=[5**i for i in range(K)];A=x[:];pairs=[];exp=K
    for i in range(K):
        for j in range(i+1,K):
            u=5**exp;exp+=1;v=-x[i]-x[j]-u;A.extend((u,v));pairs.append((i,j,u,v))
    if len(A)!=K*K or not sidon(A) or not all(sidon(A+[-a]) for a in A):raise RuntimeError("base")
    for mask in range(1<<K):
        I=[i for i in range(K) if mask>>i&1]
        X=[-x[i] for i in I]
        D=set(x[i] for i in I[1:])
        D.update(u for i,j,u,v in pairs if i in I and j in I)
        cap=max(len(I)-1,0)+len(I)*(len(I)-1)//2
        if len(D)!=cap or not sidon([a for a in A if a not in D]+X):raise RuntimeError("attainment")
        if K==4:
            for m in range(1<<16):
                R=[a for i,a in enumerate(A) if not (m>>i&1)]
                tests+=1
                if len(A)-len(R)<cap and sidon(R+X):raise RuntimeError("smaller repair")
print("arbitrary-k sharp examples, retained subset checks",tests)
