#!/usr/bin/env python3
"""Controls for Singer p+1: brute Sidon check via GF(p^3) model for p=2,3,5,
margin >1/3 boundary, falsifier: p (Bose) margin at p^2+p+1 fails 1/3 for large p."""
import math, itertools

def gf_mul(a,b,p,mod):
    # elements as tuples deg<3, mod = irreducible poly coeffs low->high deg3
    r=[0]*5
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    for d in (4,3):
        if r[d]:
            c=r[d]
            for i in range(4): r[d-3+i]=(r[d-3+i]-c*mod[i])%p
    return tuple(r[:3])

def find_irred(p):
    for c0 in range(p):
     for c1 in range(p):
      for c2 in range(p):
        mod=[c0,c1,c2,1]
        # irreducible iff no root (deg3)
        if all((x**3+c2*x*x+c1*x+c0)%p!=0 for x in range(p)): return mod
    raise AssertionError

def singer_set(p):
    mod=find_irred(p)
    elems=[(a,b,c) for a in range(p) for b in range(p) for c in range(p)]
    units=[e for e in elems if e!=(0,0,0)]
    # find generator
    for g in units:
        seen=set(); cur=(1,0,0)
        for _ in range(p**3-1):
            seen.add(cur); cur=gf_mul(cur,g,p,mod)
        if len(seen)==p**3-1: break
    else: raise AssertionError("no generator")
    idx={}
    cur=(1,0,0)
    for k in range(p**2+p+1):
        # cur in GF(p)+GF(p)g up to scalar: check projective line membership
        # lab points: (1,0,0) dir and g+c dirs; scalar multiples
        for s in range(1,p):
            v=tuple((s*x)%p for x in cur)
            if v[1:]==(0,0) or (v[0]-g[0]*1)%p is not None:
                pass
        idx[k]=cur; cur=gf_mul(cur,g,p,mod)
    # direct: exponents k where g^k = s*(1) or s*(g+c)
    labs=[(1,0,0)]+[tuple((g[i]+(c if i==0 else 0))%p for i in range(3)) for c in range(p)]
    S=[]
    cur=(1,0,0)
    for k in range(p**2+p+1):
        for lab in labs:
            if any(tuple((s*x)%p for x in lab)==cur for s in range(1,p)):
                S.append(k+1); break
        cur=gf_mul(cur,g,p,mod)
    return S

def is_sidon(S):
    seen={}
    for a,b in itertools.product(S,S):
        if a+b in seen and seen[a+b] not in ((a,b),(b,a)): return False
        seen[a+b]=(a,b)
    return True

for p in (2,3,5):
    S=singer_set(p)
    assert len(S)==p+1, (p,S)
    assert all(1<=x<=p*p+p+1 for x in S), (p,S)
    assert is_sidon(S), (p,S)
    print(f"p={p} S={S} Sidon OK")
# margin boundary: (p+1)-sqrt(p^2+p+1) > 1/3 all p>=2, ->1/2
for p in [2,3,5,100,10007]:
    m=(p+1)-math.sqrt(p*p+p+1)
    assert m>1/3 and m<0.5, (p,m)
print("margin >1/3, <1/2 OK; p=2 margin", 3-math.sqrt(7))
# falsifier: Bose size p at N=p^2+p+1 does NOT beat sqrt+1/3 for p>=3
for p in [3,5,100]:
    assert p <= math.sqrt(p*p+p+1)+1/3
print("falsifier OK: size-p set insufficient at Singer N")
print("ALL PASS")
