"""Exact finite regression, not a proof of the uniform asymptotic gap."""
from itertools import combinations, product

def main():
    n = 9
    sets = checks = 0
    for k in range(n + 1):
        for a in combinations(range(n), k):
            pairs = list(combinations(a, 2))
            ds = [y - x for x, y in pairs]
            if len(ds) != len(set(ds)):
                continue
            sets += 1
            for labels in product(range(3), repeat=k):
                owner = dict(zip(a, labels))
                for H in range(n):
                    full = {y - x for x, y in pairs if y - x <= H}
                    inner = {y - x for x, y in pairs if y - x <= H and owner[x] == owner[y]}
                    cross = {y - x for x, y in pairs if y - x <= H and owner[x] != owner[y]}
                    U = set(range(1, H + 1))
                    strict, glob = U - inner, U - full
                    assert strict == glob | cross and not glob & cross
                    assert len(strict) == len(glob) + len(cross)
                    checks += 1
    # Explicit warning against charging strict holes to global D:
    a = (0, 1, 3)
    owner = {0: 0, 1: 1, 3: 1}
    pairs = list(combinations(a, 2))
    full = {y-x for x,y in pairs}
    inner = {y-x for x,y in pairs if owner[x] == owner[y]}
    cross = {y-x for x,y in pairs if owner[x] != owner[y]}
    assert full == {1,2,3} and inner == {2} and cross == {1,3}
    print(f"{sets} Sidon sets, {checks} exact ownership/window checks passed")
    print("A={0,1,3}, H=3: strict holes={1,3}, global holes=empty")

if __name__ == "__main__":
    main()
