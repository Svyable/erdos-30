from itertools import combinations, product


def diffs(A):
    return [b-a for a,b in combinations(sorted(A),2)]


def sidon(A):
    d=diffs(A)
    return len(d)==len(set(d))


def forbidden(F,d,R):
    # Distinct labels: (coefficient of x, constant).
    assert sidon(F) and d>0 and not ({d}|R)&set(diffs(F)) and d not in R
    labels=[(0,a) for a in sorted(F)]+[(1,0),(1,d)]
    edges=[(a-c,b-e) for i,(a,b) in enumerate(labels)
           for j,(c,e) in enumerate(labels) if i!=j]
    bad={a-h for a in F for h in (0,d)}
    for (a,b),(c,e) in combinations(edges,2):
        if a==c:
            if b==e: raise AssertionError('persistent collision')
        elif (e-b)%(a-c)==0:
            bad.add((e-b)//(a-c))
    for a,b in edges:
        if a:
            for r in R:
                for v in (r,-r):
                    if (v-b)%a==0: bad.add((v-b)//a)
    return bad


def require(ok):
    if not ok: raise AssertionError('failed')


def run():
    cases=checks=relative=0
    for k in range(5):
        for seq in combinations(range(8),k):
            F=set(seq)
            if not sidon(F): continue
            avail=set(range(1,7))-set(diffs(F))
            for d in sorted(avail):
                for R in [set(),avail-{d}]:
                    bad=forbidden(F,d,R);cases+=1
                    for x in range(-12,16):
                        P={x,x+d}; A=F|P
                        actual=bool(P&F) or not sidon(A) or bool(R&set(diffs(A)))
                        require((x in bad)==actual);checks+=1
                    for t in range(k+1):
                        E=set(seq[:k-t]); old=F-E
                        eligible={x for x in range(-12,16) if not ({x,x+d}&E)
                                  and sidon(E|{x,x+d})}
                        bound=2*t+24*t*(k+2)**2+4*k*len(R)
                        require(len(eligible&bad)<=bound);relative+=1
    print('forbidden-set cases',cases,'exact membership comparisons',checks,'relative bounds',relative)
    F={0,1,4};d=2;R=set();bad=forbidden(F,d,R)
    require(10 not in bad and 5 in bad and not ({5,7}&F))
    require(forbidden(set(),1,{2,3})==set())
    require(10 in forbidden({0},1,{10}) and 10 not in forbidden({0},1,set()))
    print('positive, collision, boundary, reservation controls pass')


if __name__=='__main__': run()
