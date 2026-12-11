"""Finite replay of an explicit rectangle-free reflected Sidon family."""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def family(n):
    B = []
    for i in range(n):
        a = 32*n*5**i
        B += [-a, -a+3*n+i, a+i, a+i+5*n+i]
    return sorted(B)

for n in range(1, 33):
    B = family(n)
    sums = [x+y for x,y in combinations_with_replacement(B,2)]
    assert len(sums) == len(set(sums)), n
    edges = [(x,y) for x,y in combinations(B,2) if 0 <= x+y <= 7*n]
    nbr = {x: [] for x in B}
    for x,y in edges:
        nbr[x].append(y)
        nbr[y].append(x)
    W = Counter(v-u for x in B for u,v in combinations(sorted(nbr[x]),2))
    assert len(edges) == 3*n
    assert sorted(map(len,nbr.values())) == [1]*(2*n)+[2]*(2*n)
    assert sum(W.values()) == 2*n and max(W.values()) == 1
print("PASS: n=1..32; 32 Sidon configurations; 1584 edges, 1056 wedges; all displacement ledgers singleton")
