"""Exact finite stress test of rectangle transposition and uniqueness."""
from itertools import combinations
from collections import defaultdict

cases = wedges = rectangles = 0
for mask in range(1 << 15):
    marks = [i for i in range(15) if mask >> i & 1]
    gaps = [b - a for a, b in combinations(marks, 2)]
    if len(gaps) != len(set(gaps)):
        continue
    for lo, hi in ((0, 28), (5, 14), (8, 20), (12, 16)):
        starts = defaultdict(set)
        for u, v in combinations(marks, 2):
            for x in marks:
                if x != u and x != v and lo <= x + u <= hi and lo <= x + v <= hi:
                    starts[v - u].add(x + u)
        cases += 1
        wedges += sum(map(len, starts.values()))
        seen = {}
        for d, slots in starts.items():
            for s, t in combinations(sorted(slots), 2):
                e = t - s
                assert d != e and s in starts.get(e, ()) and s + d in starts.get(e, ())
                assert seen.setdefault((d, e), s) == s
                rectangles += 1
print(f"PASS: {cases} Sidon/window configurations, {wedges} wedges, "
      f"{rectangles} directed rectangle checks")
