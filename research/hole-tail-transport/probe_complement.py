"""Exact tests of complementary slots and endpoint supply suppression."""
from itertools import combinations, combinations_with_replacement
from math import isqrt
from probe_transition import bose, ruzsa


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def spectra(A):
    D = {a-b for a in A for b in A}
    S = {a+b: (a,b) for a,b in combinations_with_replacement(sorted(A),2)}
    check(len(S) == len(A)*(len(A)+1)//2, ("not Sidon", A))
    return D,S


def slots(row):
    a,b,c,e = row
    if c == e:
        return [c-b]
    if b < c:
        return [c-b,e-b]
    return [e-b,e-a]


def shift_rows(A,t,W,D,S):
    M = max(A)
    E = {z for z in A if z >= M-2*W}
    B = [b for b in A if M-W <= b+t <= M]
    located = []
    rows = []
    for b in B:
        for a in A:
            d = a-b-t
            if d <= 0 or d in D:
                continue
            located.append(d)
            if a+b+t in S:
                c,e = S[a+b+t]
                check({a,b,c,e} <= E, "endpoint localization")
                rows.append((a,b,c,e))
    check(len(set(located)) == len(located), "located owner reuse")
    return E,located,rows


def analyze(A,W):
    D,S = spectra(A)
    M = max(A)
    E = {a for a in A if a >= M-2*W}
    DE = {a-b for a in E for b in E}
    records = []
    for t in range(1,W+1):
        if t in D:
            continue
        _,located,rows = shift_rows(A,t,W,D,S)
        comp = {q for q in DE if q > 0 and t-q in DE}
        used = [q for r in rows for q in slots(r)]
        check(len(used)==len(set(used)), ("cross slot reused", A,t))
        check(set(used)<=comp, "cross slot absent")
        diag = [c for a,b,c,e in rows if c==e]
        possible = {c for c in E if 2*c-t in S
                    and set(S[2*c-t]) <= E
                    and S[2*c-t][1]-S[2*c-t][0] > t}
        check(len(set(diag))==len(diag) and set(diag)<=possible,"diagonal centers")
        check(2*len(rows)-len(diag)<=len(comp),"count packing")
        check(sum(a-b+t for a,b,c,e in rows)
              <= sum(comp)+sum(c-b for a,b,c,e in rows if c==e),"weighted packing")
        cap = (len(comp)+len(possible))//2
        check(len(rows)<=min(cap,len(located)),"combined cap")
        records.append((t,len(located),len(rows),len(comp),len(possible),cap))
    return records


def fill(A,t,cut,ds):
    B=set(A)
    hi=max(A)
    for d in ds:
        check(d>0 and d!=t,"fill premise")
        D,_=spectra(B)
        if d in D:
            continue
        lo=min(B)
        p=min(cut,lo,hi)-max(hi-lo,d,t)-d-1
        B.update((p,p+d))
        D,_=spectra(B)
        check(t not in D and d in D,"remote missing/filled")
    D,_=spectra(B)
    check(all(d in D for d in ds),"all filled")
    check(t not in D and {a for a in B if a>=cut}=={a for a in A if a>=cut},
          "missing t or terminal changed")
    return sorted(B)


def suppression_test(A,W,t):
    M=max(A)
    D,S=spectra(A)
    check(t not in D and 1<=t<=W,"suppression hypothesis")
    E={a for a in A if a>=M-2*W}
    C=fill(A,t,M-2*W,[d for d in range(1,W+1) if d!=t])
    D1,S1=spectra(C)
    _,_,R=shift_rows(C,t,W,D1,S1)
    check(all(a-b-t==t for a,b,c,e in R),"non-t charge survived")
    check(len(R)<=1,"multiple survivors")
    if 2*t not in {a-b for a in E for b in E}:
        check(not R,"zero-supply extension failed")
    return len(R)


def main():
    A=[0,1,7,9]
    r=next(r for r in analyze(A,6) if r[0]==3)
    check(r==(3,3,1,3,0,1),("strict offdiagonal control",r))
    # Missing t is essential even on a true Sidon set.
    spectra([0,1,4,6])
    check(1 in slots((4,0,1,4)) and 1 in slots((6,0,1,6)),"occupied shift falsifier")
    # A nonzero protected row disappears when all short lags except t are filled.
    check(suppression_test(A,6,3)==0,"strict suppression control")
    # t itself can survive, so the 2t obstruction is meaningful.
    check(suppression_test([0,3,4],4,2)==1,"residual t control")

    nsets=shifts=strict=suppressed=survivors=0
    for N in range(2,13):
        for k in range(2,min(6,N+2)):
            for A in combinations(range(N+1),k):
                if A[0]!=0 or A[-1]!=N:
                    continue
                if len({a+b for a,b in combinations_with_replacement(A,2)})!=k*(k+1)//2:
                    continue
                nsets+=1
                for W in sorted({1,max(1,N//2),N}):
                    R=analyze(A,W)
                    shifts+=len(R)
                    strict+=sum(r[5]<r[1] for r in R)
                    if W<=6:
                        for t,*_ in R:
                            survivors+=suppression_test(A,W,t)
                            suppressed+=1
    print("PASS exhaustive sets",nsets,"shifts",shifts,"strict",strict,
          "suppression",suppressed,"residual survivors",survivors)
    print("family p endpoint_marks shifts strict max_old max_new max_rows sum_old sum_combined")
    for p in (17,31,61,127,251):
        for name,fn in (("Ruzsa",ruzsa),("Bose",bose)):
            A=fn(p)
            W=isqrt(isqrt((max(A)+1)**3))
            E={a for a in A if a>=max(A)-2*W}
            R=analyze(A,W)
            print(name,p,len(E),len(R),sum(r[5]<r[1] for r in R),
                  max((r[1] for r in R),default=0),max((r[5] for r in R),default=0),
                  max((r[2] for r in R),default=0),sum(r[1] for r in R),
                  sum(min(r[1],r[5]) for r in R))


if __name__=="__main__":
    main()
