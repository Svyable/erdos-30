from fractions import Fraction as Q
from itertools import combinations
from math import comb

def require(ok, msg):
    if not ok:
        raise AssertionError(msg)

def band_tail(S,T,b,err):
    require(len(S)==len(T) and all(x<=b for x in T),'premises')
    require(sum(S)<=sum(T)+err,'mass')
    H={x for x in S if x>b}
    L={x for x in S-T if x<=b}
    require(len(H)**2<=len(L)*b+err,'rank-tail')

def cyclic(A,m):
    k=len(A)
    require(len({(y-x)%m for x in A for y in A if x!=y})==m-1,'perfect')
    A=sorted(A)
    g=[A[i+1]-A[i] for i in range(k-1)]+[m+A[0]-A[-1]]
    require(len(set(g))==k and sum(g)==m,'gaps')
    a=(k+1)//2
    U=set()
    low1=sum(x<a for x in g)
    count=0
    for r in range(1,min(k,8)):
        S={sum(g[(i+j)%k] for j in range(r)) for i in range(k)}
        require(len(S)==k and not U&S and sum(S)==r*m,'block owners')
        U|=S
        B=set(range(a,a+r*k))
        require(sum(U)<=sum(B),'prefix mass')
        require(sum(x<a for x in U)<=r*low1,'prefix low outliers')
        band_tail(U,B,a+r*k-1,0)
        count+=1
    T=max(max(g),a+k-1)
    B=set(range(a,a+k))
    band_tail({T-x for x in g},{T-x for x in B},T-a,sum(B)-m)
    return count

def main():
    subsets=[set(c) for k in range(9) for c in combinations(range(8),k)]
    checks=0
    for S in subsets:
        for T in subsets:
            if len(S)==len(T):
                band_tail(S,T,max(T,default=0),sum(S)-sum(T))
                checks+=1
    print('finite rank-tail comparisons',checks)
    sets=rows=0
    for k in range(2,6):
        m=k*k-k+1
        for A in combinations(range(m),k):
            if len({(y-x)%m for x in A for y in A if x!=y})==m-1:
                rows+=cyclic(A,m)
                sets+=1
    print('perfect cyclic sets',sets,'prefix checks',rows)
    qchecks=0
    for n in range(1,51):
        a,b=Q(4*n-1),Q(4*n+1)
        for j in range(21):
            z=Q(j,20)
            def defect(c):
                d=(1-z)/c+z*c/(c*c-1)-c/(c*c-z)
                require(d==z*(1-z)/(c*(c*c-1)*(c*c-z)),'exact chord')
                return d
            require(defect(a)>=defect(b)>=0,'paired secant')
            qchecks+=1
    require(Q(11,14)+Q(111,250)/Q(157,50)==Q(10189,10990)<Q(928,1000),'coefficient')
    require(7*Q(15,2)*Q(2,10**6)<Q(11,1000)**2,'prefix high')
    require(2*(Q(11,1000)+Q(14,10**6))<Q(25,1000),'prefix symmetric difference')
    require(-Q(7,33)+Q(1,20)<-Q(1,7),'Fourier contradiction margin')
    require(Q(928,1000)*Q(101,100)<Q(94,100),'nonflat margin')
    print('exact secant comparisons',qchecks,'and all rational margins pass')
if __name__=='__main__':
    main()
