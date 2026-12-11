from bisect import bisect_right
from collections import Counter
from random import Random

rng = Random(17)
checked = 0
for _ in range(400):
    n = rng.randrange(20, 160)
    L = [i for i in range(1, 7) if rng.randrange(3) < 2]
    R = [i for i in range(n - 5, n + 1) if rng.randrange(3) < 2]
    M = [i for i in range(7, n - 5) if rng.randrange(6) == 0]
    m = len(M)
    discrepancy = max(abs(n * bisect_right(M, j) - m * j) for j in range(n + 1))
    displacement = max((abs(l + r - (n + 1)) for l in L for r in R), default=0)
    counts = Counter(l + r - z for l in L for r in R for z in M)
    for _ in range(100):
        a = rng.randrange(1, n + 1)
        b = rng.randrange(a, n + 1)
        observed = sum(counts[j] for j in range(a, b + 1))
        scale = len(L) * len(R)
        assert abs(n * observed - scale * m * (b - a + 1)) <= scale * (
            2 * discrepancy + m * displacement
        )
        checked += 1
print(f"{checked} exact interval controls")
