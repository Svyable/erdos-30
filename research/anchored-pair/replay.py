"""Exact GF(p²) anchored-line replay; finite controls, not proof."""
from itertools import combinations

def field(p):
    # Pick X²-tX-u irreducible over F_p, including characteristic 2.
    t,u=next((t,u) for t in range(p) for u in range(p)
             if all((x*x-t*x-u)%p for x in range(p)))
    def mul(x,y):
        a,b=x;c,d=y
        return ((a*c+u*b*d)%p,(a*d+b*c+t*b*d)%p)
    one=(1,0)
    elements=[(a,b) for a in range(p) for b in range(p) if (a,b)!=(0,0)]
    for g in elements:
        powers=[one]
        while True:
            x=mul(powers[-1],g)
            if x==one: break
            powers.append(x)
        if len(powers)==p*p-1:
            return powers,mul
    raise AssertionError("no generator")

def sidon(A):
    diffs=[b-a for a,b in combinations(sorted(A),2)]
    return len(diffs)==len(set(diffs))

def run():
    rulers=extensions=bad=0
    for p in (2,3,5,7,11,13,17,19):
        powers,mul=field(p)
        m=len(powers); logs={x:i for i,x in enumerate(powers)}
        for d in range(1,p):
            x,y=powers[d]; beta=((x-1)%p,y)
            line=[((1+beta[0]*c)%p,beta[1]*c%p) for c in range(p)]
            assert (0,0) not in line and beta[1]!=0
            D=sorted(logs[x] for x in line)
            assert len(D)==p and 0 in D and d in D and sidon(D)
            cyc=[(b-a)%m for a in D for b in D if a!=b]
            assert len(cyc)==len(set(cyc))
            rulers+=1
            for N in range(d+1,p):
                for a in range(1,N-d+1):
                    b=a+d
                    C=[a+x for x in D]
                    T=[x for x in C if x>N]
                    U=[a,b]+T
                    assert all(N<x<=p*p+a for x in T)
                    assert len(U)+N>=p and sidon(U)
                    extensions+=1
        # Gap p+1 belongs to the prime subfield whenever p>2.
        if p>2:
            x,y=powers[p+1]
            assert y==0 and x!=1
            assert any((1+(x-1)*c)%p==0 for c in range(p))
            bad+=1
    assert rulers==69 and extensions==2146 and bad==7, (rulers,extensions,bad)
    print(rulers,extensions,bad)
if __name__=="__main__":
    run()
