from itertools import combinations_with_replacement
from math import isqrt


def require(flag, msg):
    if not flag:
        raise RuntimeError(msg)


def bose(p):
    D = next(i for i in range(2, p) if pow(i, (p - 1) // 2, p) != 1)
    M = p * p - 1
    for digit in range(p, p * p):
        gx, gy = digit % p, digit // p
        x, y = (1, 0)
        labels = []
        for i in range(M):
            if y == gy:
                labels.append(i)
            x, y = (x * gx + D * y * gy) % p, (x * gy + y * gx) % p
            if (x, y) == (1, 0):
                break
        if i == M - 1 and (x, y) == (1, 0):
            require(len(labels) == p, "Bose label count")
            return M - 1, labels
    raise RuntimeError("no primitive element")


def geometry(A, N, W, L, t):
    rows = {a + b: (a, b) for a, b in combinations_with_replacement(A, 2)}
    require(len(rows) == len(A) * (len(A) + 1) // 2, "not a strong Sidon set")
    owners = {v - u: u for u in A for v in A if u < v}
    require(t not in owners and t > 0, "shift must be a missing positive lag")
    directed_pairs = set()
    E = M = 0
    for b in A:
        x = b + t
        if not (N - W <= x <= N):
            continue
        E_x = M_x = F_x = K_x = D_x = 0
        w = lambda c: max(0, c - x - L)
        for a in A:
            row = rows.get(x + a)
            if a > x and a - x not in owners:
                M_x += w(a)
            if row is None:
                F_x += w(a)
                continue
            c1, c2 = row
            d_row = w(a)
            for c in set(row):
                d = c2 if c == c1 else c1
                charge = min(max(0, x - d), w(c))
                K_x += charge
                d_row += charge - w(c)
                if c <= x:
                    continue
                h = c - x
                require(owners.get(h) == d and owners.get(h + t) == b, "paired owners")
                retain = max(0, min(c, a) - x - L)
                require(retain == w(c) - charge, "upper-endpoint coefficient")
                if retain:
                    require(c != a and (c, a) not in directed_pairs, "upper endpoint injection")
                    directed_pairs.add((c, a))
                E_x += retain
            require(d_row >= 0, "negative row dissipation")
            if c1 != c2 and min(row) >= x + L:
                require(d_row == L, "same-side dissipation")
            D_x += d_row
        require(M_x + K_x == F_x + D_x, "complement identity")
        E_paired = sum(max(0, min(x + h, owners[h] + h) - x - L)
                       for h in owners if owners.get(h + t) == b)
        require(E_x == E_paired, "paired-lag sum mismatch")
        E += E_x
        M += M_x
    cap = sum(max(0, min(c, a) - (N - W + L)) for c in A for a in A if c != a)
    require(E <= cap, "directed upper-pair capacity")
    require(M <= sum(max(0, h - L) for h in range(1, W + 1) if h not in owners),
            "missing-lag capacity")
    return E, set(owners)


def main():
    for p, want in {11: (16, 0), 101: (144, 251), 199: (0, 650), 401: (0, 6935)}.items():
        N, A = bose(p)
        W = isqrt(isqrt(N ** 3))
        f, D = geometry(A, N, W, W // 4, p + 1)
        r, D_ref = geometry(sorted(N - a for a in A), N, W, W // 4, p + 1)
        require(D == D_ref and (f, r) == want, "genuine same-lag reflection control")
        print(f"p={p} N={N} W={W} E={f}/{r}")
    count = 0
    for mask in range(1 << 9):
        A = [a for a in range(9) if mask >> a & 1]
        if len({a + b for a, b in combinations_with_replacement(A, 2)}) != len(A) * (len(A) + 1) // 2:
            continue
        lags = {v - u for u in A for v in A if u < v}
        for t in range(1, 6):
            if t not in lags:
                for W in (3, 8):
                    for L in sorted({0, W // 4, W}):
                        geometry(A, 8, W, L, t)
                        count += 1
    print(f"{count} exact finite controls")


if __name__ == "__main__":
    main()
