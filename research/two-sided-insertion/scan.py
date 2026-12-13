#!/usr/bin/env python3
"""Exact replayable punctured scan, independent of any asymptotic claim."""
from pathlib import Path
import subprocess, sys, tempfile
from math import gcd, sqrt
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'singer-gap-unbounded'))
from check_dilates import singer

def require(ok,msg):
    if not ok: raise ValueError(msg)

def cut(M,D,u,j,r):
    require(gcd(M,u)==1,"nonunit")
    a=sorted(u*x%M for x in D); k=len(a)
    start=a[(j+r+1)%k]
    B=sorted(1+(x-start)%M for x in a if x not in {a[(j+t)%k] for t in range(1,r+1)})
    ds=[y-x for i,x in enumerate(B) for y in B[i+1:]]
    require(len(B)==k-r and len(set(ds))==len(ds),"not Sidon")
    require(B[0]==1,"cut start")
    return B

def main():
    # q=401,499,601: complete half-orbit; q=1009,1601: sampled.
    with tempfile.TemporaryDirectory() as td:
        exe=str(Path(td)/"scan")
        subprocess.run(["c++","-O3","-std=c++17",str(Path(__file__).with_name("scan.cpp")),"-o",exe],check=True)
        for p,budget in ((401,10**9),(499,10**9),(601,10**9),(1009,40000),(1601,40000)):
            M,D,_=singer(p)
            result=subprocess.check_output([exe],input=f"{M} {len(D)} {budget}\n"+" ".join(map(str,D))+"\n",text=True)
            print(f"q={p} M={M}\n"+result,flush=True)
            for row in result.splitlines()[1:]:
                r,g,u,j,N,k=map(int,row.split())
                B=cut(M,D,u,j,r)
                require((N,k)==(B[-1],len(B)),"bad scanner result")
                C=0
                while k>C and (k-C-1)**2>N and k>C+1:
                    C+=1
                print(f"q={p} r={r}: h({N})>={k}, surplus>{C}; approx {k-sqrt(N):.6f}",flush=True)
if __name__=="__main__": main()
