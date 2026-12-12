from replay import require,rows,sidon,cut,old_budget
from math import isqrt
from itertools import combinations

def bose_chowla(p):
    d=next(x for x in range(2,p) if pow(x,(p-1)//2,p)==p-1)
    q=p*p-1
    factors=[r for r in range(2,q+1) if q%r==0 and all(r%a for a in range(2,isqrt(r)+1))]
    def mul(a,b):
        return ((a[0]*b[0]+d*a[1]*b[1])%p,(a[0]*b[1]+a[1]*b[0])%p)
    def exp(a,k):
        r=(1,0)
        while k:
            if k&1:r=mul(r,a)
            a=mul(a,a);k//=2
        return r
    theta=next((a,b) for a in range(p) for b in range(1,p) if all(exp((a,b),q//r)!=(1,0) for r in factors))
    A=[];v=(1,0)
    for i in range(q):
        if v[1]==theta[1]:A.append(i)
        v=mul(v,theta)
    require(len(A)==p and sidon(A),('Bose-Chowla',p))
    return tuple(A)

def choose2(n):return n*(n-1)//2

def occupancy(A,M,l,r):
    V={a for a in A if l<=a<=r}
    return choose2(len(V))-choose2(len(V-M))

def main():
    count=better=worse=nonzero=0; best=None
    for p in (11,23,47,101):
        A=bose_chowla(p); N=A[-1]-A[0]+1
        for num in (4,5,6,7):
            W=int(N**(num/8)); X=max(1,int(N**.75)//2)
            L=tuple(a for a in A if a<=A[0]+X);R=tuple(a for a in A if a>=A[-1]-X)
            require(not set(L)&set(R),('end blocks',p))
            M=set(A)-set(L)-set(R)
            spent={y-x for Z in (L,R) for x,y in combinations(Z,2) if y-x<=W}
            P={(x,y) for x,y in rows(A) if y-x<=W and (x in M or y in M)}
            for S in (tuple(sorted(set(L)|{r-W for r in R})),A,tuple(range(A[0],A[-1]+1,max(1,isqrt(N))))):
                mass,O,U=cut(P,S,W)
                require(mass==sum(occupancy(A,M,s,s+W) for s in S),('window occupancy',p,W,S))
                require(O==sum(occupancy(A,M,t,s+W) for s,t in zip(S,S[1:])),('overlap occupancy',p,W,S))
                require(mass==U+O and U<=W-len(spent),('cut',p,W,S))
                new=W-len(spent)+O;old=old_budget(S,W,spent)
                require(mass<=min(new,old),('bounds',p,W,S))
                count+=1;nonzero+=mass>0;better+=new<old;worse+=new>old
                if mass and new<old and (best is None or old*best[1]>best[0]*new):best=(old,new,p,W,mass,O,len(S))
    print(f'PASS {count} Bose-Chowla cuts; {nonzero} nonempty; new tighter {better}, old tighter {worse}; best old/new,p,W,J,O,anchors={best}')

if __name__=='__main__':main()
