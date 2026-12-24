"""Exact finite controls for the signed-triple theorem; not its proof."""
from itertools import combinations
from collections import defaultdict

def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)

def sidon(A):
    sums = [a+b for i,a in enumerate(A) for b in A[i:]]
    return len(sums) == len(set(sums))

def signatures(A):
    out = defaultdict(set)
    for Q in combinations(A, 4):
        if sum(Q) % 2:
            continue
        t = sum(Q)//2
        for d in Q:
            L = tuple(sorted(abs(m-(t-d)) for m in Q if m!=d))
            if len(set(L)) == 3 and 0 not in L:
                out[L].add(t-d)
    return out

def occurs(A):
    D = max(A)-min(A)
    out = defaultdict(set)
    # Two occurrences with distinct positive lags cannot lie both outside
    # the range of A: one would have same-sign collisions. Any mirror
    # point lies in [min(A)-D,max(A)+D], which includes all repeats.
    for y in range(min(A)-D,max(A)+D+1):
        lags = sorted({abs(m-y) for m in A} - {0})
        for L in combinations(lags,3):
            out[L].add(y)
    return out

A = (0,3,4,11)
require(sidon(A), "positive control not Sidon")
require(occurs(A)[(2,5,6)] == {-2,5,6,9}, "four mirrors")
require(not sidon((0,1,2)), "negative control unexpectedly Sidon")
require(occurs((0,1,2))[(1,2,3)] == {-1,3}, "negative control")
A = (0,1,2,5,7)
sigs = signatures(A)
require((1,2,3) in sigs and (2,3,4) in sigs, "pair-determination negative control")
require(not sidon(A), "pair control unexpectedly Sidon")
sets = repeated = pair_checks = 0
for k in range(3,7):
    for R in combinations(range(1,15),k-1):
        A = (0,)+R
        if not sidon(A):
            continue
        sets += 1
        ss = signatures(A)
        for L,Y in occurs(A).items():
            if len(Y)>1:
                require(Y == ss[L],(A,L,Y,ss[L]))
                repeated += 1
        pair_owner = {}
        for L in ss:
            for P in combinations(L,2):
                require(P not in pair_owner or pair_owner[P]==L,(A,P,L))
                pair_owner[P]=L
                pair_checks += 1
print("PASS", sets, "Sidon controls", repeated, "repeated triples", pair_checks, "pair checks")
