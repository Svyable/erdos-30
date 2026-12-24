"""Exact six-mirror sharpness check, independent of Lean graph reduction."""
from itertools import combinations_with_replacement
A = [32,49,11,45,50,43,-92,-127,-137,-104]
I = A[:6]
O = A[6:]
def sidon(vals):
    sums = [a+b for a,b in combinations_with_replacement(vals,2)]
    return len(set(sums)) == len(sums)
def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)
require(sidon(A), "old marks not Sidon")
require(all(-x not in A and sidon(A+[-x]) for x in A), "single reflection unsafe")
best = 10
best_surviving = 10
optimal = []
hist = {}
for mask in range(1 << len(A)):
    retained = [x for i,x in enumerate(A) if mask & (1<<i)]
    if not sidon(retained+[-x for x in I]):
        continue
    deletions = len(A)-len(retained)
    hist[deletions] = hist.get(deletions,0)+1
    if deletions < best:
        best = deletions
        optimal = [retained]
    elif deletions == best:
        optimal.append(retained)
    if any(x in I for x in retained):
        best_surviving = min(best_surviving,deletions)
require(best == 6 and best_surviving == 7 and optimal == [O], "threshold mismatch")
require(sidon([32,-137,-104]+[-x for x in I]), "attaining survivor fixture failed")
print("PASS: 1024 subsets, unique six-deletion optimum, survivor optimum seven; histogram",hist)
