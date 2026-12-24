"""Exact greedy compression of the reflected graph witness.
No solver, random numbers, floating point, or assert-based checks.
"""
from itertools import combinations, combinations_with_replacement

def require(ok, message):
    if not ok:
        raise ValueError(message)

def vectors(n, edges):
    d = n + len(edges)
    result = [tuple(int(i == j) for j in range(d)) for i in range(n)]
    for k, (a, b) in enumerate(edges):
        p = [0] * d
        p[n + k] = 1
        q = [-x for x in p]
        q[a] = q[b] = -1
        result += [tuple(p), tuple(q)]
    return result

def compress(n, edges):
    marks = vectors(n, edges)
    d = len(marks[0])
    signed = marks + [tuple(-x for x in v) for v in marks]
    sums = sorted({tuple(a + b for a, b in zip(x, y))
                   for x, y in combinations_with_replacement(signed, 2)})
    buckets = [[] for _ in range(d)]
    for a, b in combinations(sums, 2):
        v = tuple(x-y for x, y in zip(a, b))
        j = max(i for i, x in enumerate(v) if x)
        buckets[j].append(v)
    weights = []
    for j in range(d):
        forbidden = set()
        for v in buckets[j]:
            r = -sum(a*b for a, b in zip(v, weights))
            q, rem = divmod(r, v[j])
            if rem == 0 and q > 0:
                forbidden.add(q)
        t = 1
        while t in forbidden:
            t += 1
        weights.append(t)
    def dot(v):
        return sum(a*b for a, b in zip(v, weights))
    B = (2 * len(marks))**4 + 1
    require(max(weights) <= B, "weight bound")
    require(len({dot(v) for v in sums}) == len(sums), "nonzero relation collapsed")
    result = [dot(v) for v in marks]
    require(max(map(abs, result)) <= d * B, "magnitude bound")
    return result, weights, len(sums)

def is_sidon(items):
    if len(set(items)) != len(items):
        return False
    seen = set()
    for a, b in combinations_with_replacement(items, 2):
        v = a + b
        if v in seen:
            return False
        seen.add(v)
    return True

def check():
    g = subsets = pair_sums = max_w = max_mark = 0
    for n in range(2, 5):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1, 1 << len(all_edges)):
            edges = [e for i, e in enumerate(all_edges) if mask >> i & 1]
            marks, w, s = compress(n, edges)
            g += 1
            pair_sums += s
            max_w = max(max_w, max(w))
            max_mark = max(max_mark, max(map(abs, marks)))
            require(is_sidon(marks), "old marks not Sidon")
            require(all(-a not in marks and is_sidon(marks + [-a]) for a in marks),
                    "individual reflection not safe")
            new = [-a for a in marks[n:]]
            for keep in range(1 << len(marks)):
                subsets += 1
                old = [a for i, a in enumerate(marks) if keep >> i & 1]
                cover = all(not (keep >> u & 1 and keep >> v & 1) for u, v in edges)
                expect = (keep >> n).bit_count() <= 1 and cover
                require(is_sidon(old + new) == expect, "repair mismatch")
    require((g, subsets, pair_sums) == (71, 250992, 13015), "coverage")
    require(not is_sidon([0, 1, 2]), "non-Sidon falsifier")
    require(not is_sidon([5, 5]), "duplicate falsifier")
    print(f"PASS: {g} graphs, {subsets} subsets, {pair_sums} signed pair-sum vectors; "
          f"max weight {max_w}, max magnitude {max_mark}")

if __name__ == "__main__":
    check()
