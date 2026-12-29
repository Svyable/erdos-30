#!/usr/bin/env python3
"""Exact rational regression tests, not proofs of asymptotic Sidon assertions."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path
import subprocess
import sys

def check(ok, message):
    if not ok:
        raise AssertionError(message)

def g(u):
    u = abs(u)
    return F(2,3)*(2-3*u+u**3) if u <= 1 else F(0)

def replay(a, m):
    diffs = [b-c for c,b in combinations(a,2)]
    realized = set(diffs)
    missing = set(range(1,m+1)) - realized
    D = sum((g(F(d,m)) for d in missing),F(0))
    E = len(missing.intersection(range(1,m//2+1)))
    Q = m*sum((g(F(b-c,m)) for b in a for c in a),F(0))
    B = m*m+F(4,3)*(len(a)-1)*m+F(1,3)
    check(D >= F(5,12)*E, "early missing weight lower bound")
    return Q == B-2*m*D

count = 0
sets = 0
for mask in range(1<<10):
    a = [i+1 for i in range(10) if mask>>i&1]
    diffs = [b-c for c,b in combinations(a,2)]
    if len(diffs) != len(set(diffs)):
        continue
    sets += 1
    for m in range(1,13):
        check(replay(a,m), f"energy identity {a=} {m=}")
        count += 1
check(not replay([1,2,3],4),"non-Sidon falsifier")
check(replay([1],1),"singleton boundary")
check(replay([],1),"empty boundary")

# The scalar threshold: sample integer q and exact floor(M) at the
# optimal scale, and compare the rational inequality at the claimed cutoff.
for q in [57,100,1000,10000,100000,1000000]:
    M = isqrt(2*q**6)
    D = F(q*q,240)
    k = q*q+F(47,50)*q+3
    W = q**4+F(2,3)*M
    check((k*M)**2 > W*(M*M+F(4,3)*k*M+F(1,3)-2*M*D),
          f"coefficient cutoff {q=}")
    check(F(7071,5000)*q**3<=M<=F(14143,10000)*q**3, "floor scales")

# This explicitly falsifies an unconditional deduction from the scalar
# relaxation if the missing-energy premise is omitted. Not a Sidon set.
q = 100000
M = isqrt(2*q**6)
k = q*q+F(942,1000)*q
W = q**4-1+F(2,3)*M
B = M*M+F(4,3)*(k-1)*M+F(1,3)
check(k>q*q+F(47,50)*q+3 and (k*M)**2<=W*B,
      "zero-deficit scalar countermodel")

print(f"PASS: {sets} Sidon subsets, {count} exact energy/weight checks; 6 scale cutoffs; non-Sidon and scalar falsifiers.")
