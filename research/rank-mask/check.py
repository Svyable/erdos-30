from itertools import combinations
from math import comb

def diffs(A):
    return {y-x for x,y in combinations(sorted(A),2)}

def sums(A):
    return {x+y for x,y in combinations(A,2) if x>0 and y>0}

def require(p, msg):
    if not p:
        raise AssertionError(msg)

def check(L,R):
    L,R=sorted(L),sorted(R)
    if not L or not R:
        return 0,0,0
    m=min(len(L),len(R))
    D=diffs(L)|diffs(R)
    require(len(diffs(L))==comb(len(L),2) and len(diffs(R))==comb(len(R),2),'sidon')
    require(len({x+y for x in L for y in R})==len(L)*len(R),'cross')
    C=(sums(L)|sums(R))-D
    tagged=sorted([(x,i) for i,B in enumerate((L,R)) for x in B],reverse=True)
    budget=0
    for j,(y,i) in enumerate(tagged):
        B,E=(L,R) if i==0 else (R,L)
        row=[x for x in B if 0<x<y]
        same=sum(x+y in diffs(B) for x in row)
        cross=sum(x+y in diffs(E) for x in row)
        aboveB=sum(x>y for x in B)
        aboveE=sum(x>y for x in E)
        clear=sum(x+y not in D for x in row)
        require(same<=2*aboveB and cross<=aboveE,'rank cap')
        require(clear>=len(row)-2*aboveB-aboveE,'row')
        if m-2-3*j>0:
            require(clear>=m-2-3*j,'top rank')
            budget+=m-2-3*j
    require(2*len(C)>=budget,'global')
    return len(C),budget,len(tagged)

def main():
    cases=rows=0
    for mask in range(1<<13):
        A=[i for i in range(13) if mask>>i&1]
        if len(diffs(A))!=comb(len(A),2):
            continue
        for split in range(1,len(A)):
            L=[a-A[0] for a in A[:split]]
            R=[A[-1]-a for a in A[split:]]
            c,b,r=check(L,R)
            cases+=1
            rows+=r
    print('exact partitions',cases,'row checks',rows)
    for p in (11,43,101,199):
        n=(p-1)//2
        L=sorted(2*p*((i*i)%p)+i for i in range(1,n+1))
        R0=sorted(2*p*((i*i)%p)-i for i in range(1,n+1))
        R=[max(R0)-a for a in R0]
        L=[a-min(L) for a in L]
        c,b,r=check(L,R)
        print('p',p,'m',n,'clear',c,'guaranteed',(b+1)//2)
    print('all checks pass')
if __name__=='__main__':
    main()
