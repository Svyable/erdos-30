#!/usr/bin/env python3
"""Exact insertion/repair regressions and fixed punctured witnesses.
No claim of asymptotic growth. No assertions that disappear under -O."""
from itertools import combinations
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'singer-gap-unbounded'))
from check_dilates import singer
from scan import cut

def need(ok,msg):
    if not ok: raise ValueError(msg)

def subsets(A):
    a=sorted(A)
    return (set(c) for r in range(len(a)+1) for c in combinations(a,r))

def sidon(A,M=None):
    a=sorted(A)
    sums=[x+y for i,x in enumerate(a) for y in a[i:]]
    if M is not None: sums=[s%M for s in sums]
    return len(sums)==len(set(sums))

def targets(A,z,M=None):
    def red(s):return s if M is None else s%M
    return {t for t in A if red(z+t) in {red(x+y) for x in A for y in A}}

def insertion_controls(A,z,M=None,perfect=False):
    T=targets(A,z,M)
    need(z not in A and sidon(A,M),"bad control")
    def red(x):return x if M is None else x%M
    for u in A:
        hits={t for t in A if any(red(z+t)==red(u+v) for v in A)}
        need(len(hits)<=1,"shared summand reused")
    if perfect:need(len(A)<=2*len(T),"perfect target cover")
    count=0
    for B in subsets(A):
        if sidon(B|{z},M):
            need(len(T)<=2*len(A-B),"repair cost")
            if perfect:need(len(A)<=4*len(A-B),"PDS insertion cost")
            count+=1
    return count

def differences(A):
    return {y-x for x,y in combinations(sorted(A),2)}

def wrap_control(A,X,Y):
    a,b=min(A),max(A)+1
    L={x-a for x in X};R={b-y for y in Y}
    U={l+r for l in L for r in R}-(differences(L)|differences(R))
    E=len(U&differences(A));H=max(l+r for l in L for r in R)
    F=H-sum(d<=H for d in differences(A))
    m=len(X)
    count=0
    for B in subsets(A):
        if all(sidon(B|{x+b-a}) for x in X):
            r=len(A-B)
            need(E<=4*m*r,"actual external repair")
            need(m*m<=4*F+16*m*r+m+18,"actual combined bill")
            count+=1
    return count,E

def main():
    integer=modular=wrap=positive=0
    for A in subsets(range(9)):
        if not sidon(A):continue
        for z in set(range(11))-A:
            integer+=insertion_controls(A,z)
        if len(A)>=4:
            s=sorted(A);m=len(s)//2
            c,e=wrap_control(A,set(s[:m]),set(s[-m:]))
            wrap+=c;positive+=e>0
    for q in (2,3,5,7):
        M,D,_=singer(q)
        A=set(D)
        for z in set(range(M))-A:
            modular+=insertion_controls(A,z,M,True)
    need(positive>0,"vacuous wrap tests")
    # Ordinary and modular insertion constraints are NOT interchangeable.
    # The ordinary ruler below is Sidon after one insertion, although
    # the same marked residues modulo 7 are not.
    need(sidon({0,1,3,7}) and not sidon({0,1,3,7},7),"integer/modular separation")
    print(f"PASS {integer} integer repair instances, {modular} perfect modular repair instances, {wrap} wrap repairs ({positive} positive external-slot seeds)",flush=True)
    # Fixed exact scanner receipts: q, deletions, unit, start index, endpoint, cardinality.
    # q=601 complete half-orbit, q=1601 sampled half-orbit.
    for q,r,u,j,N,k,C in ((601,3,30263,339,347029,599,9),
                         (1601,4,509723,686,2520916,1598,10)):
        M,D,_=singer(q)
        B=cut(M,D,u,j,r)
        need((B[-1],len(B))==(N,k),"fixed witness changed")
        need(k>C and (k-C)**2>N,"strict surplus")
        if q==1601:
            saved=list(map(int,Path(__file__).with_name("witness-1601.txt").read_text().split()))
            need(saved==B,"literal witness mismatch")
        print(f"EXACT WITNESS q={q} h({N})>={k}, surplus>{C}",flush=True)
    print("PASS: explicit guards, both finite proof lanes",flush=True)
if __name__=="__main__":main()
