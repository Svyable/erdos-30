#!/usr/bin/env python3
"""Exact controls for cyclic Bose–Chowla gap compression (research only).

No oracle or probabilistic assumptions. The printed finite examples are not
used as substitutes for the all-primes theorem or its Lean obligations.
Run: python3 check_cyclic_gap.py && python3 -O check_cyclic_gap.py
"""

def ensure(ok, message):
    if not ok:
        raise AssertionError(message)


def ordinary_sidon(A):
    sums = [a + b for i, a in enumerate(A) for b in A[i:]]
    return len(set(sums)) == len(sums)


def modular_sidon(A, modulus):
    sums = [(a + b) % modulus for i, a in enumerate(A) for b in A[i:]]
    return len(set(sums)) == len(sums)


def bose(p):
    """Primitive-log Bose points in F_(p²) for the test primes."""
    ensure(p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31),
           "test uses a short declared prime list")
    if p == 2:
        # u²+u+1=0; characteristic two, u²=u+1.
        def mul(x, y):
            a, b = x
            c, d = y
            return ((a*c + b*d) % p, (a*d + b*c + b*d) % p)
    else:
        D = next(d for d in range(2, p) if pow(d, (p-1)//2, p) == p-1)
        # u²=D with D a non-square in F_p.
        def mul(x, y):
            a, b = x
            c, d = y
            return ((a*c + D*b*d) % p, (a*d + b*c) % p)

    m = p*p - 1
    logs = None
    for a in range(p):
        for b in range(p):
            if (a, b) == (0, 0):
                continue
            g = (a, b)
            t = (1, 0)
            table = {}
            for j in range(m):
                if t in table:
                    break
                table[t] = j
                t = mul(t, g)
            if len(table) == m and t == (1, 0):
                logs = table
                break
        if logs is not None:
            break
    ensure(logs is not None, "primitive root missing")
    B = sorted(logs[(x, 1)] for x in range(p))
    ensure(len(B) == p and modular_sidon(B, m), "Bose modular Sidon failure")
    return m, B


def run():
    # Falsifier: ordinary Sidon ≠ modular Sidon, and wrap rotation is unsafe.
    raw = [0, 1, 3]
    ensure(ordinary_sidon(raw) and not modular_sidon(raw, 5), "bad falsifier")
    wrap = sorted((a + 4) % 5 for a in raw)
    ensure(wrap == [0, 2, 4] and not ordinary_sidon(wrap),
           "ordinary Sidon shift failed to break as expected")

    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
        m, B = bose(p)
        gaps = [B[i+1]-B[i] for i in range(p-1)] + [m+B[0]-B[-1]]
        ensure(len(set(gaps)) == p and sum(gaps) == m,
               f"cyclic gap uniqueness failed p={p}")
        j = max(range(p), key=lambda i: gaps[i])
        base = B[(j+1) % p]
        C = sorted((b-base) % m + 1 for b in B)
        N = m-gaps[j]+1
        ensure(len(C) == p and max(C) == N and ordinary_sidon(C),
               f"rotation failed p={p}")
        if p >= 3:
            target = p*p-(3*p-1)//2
            ensure(N <= target, f"distinct-gap bound failed p={p}")
            ensure(16*target == (4*p-3)**2-1,
                   "exact positive three-quarter margin identity failed")
        print(f"PASS p={p:2} m={m:3} max_gap={max(gaps):3} "
              f"compressed_N={N:3} #marks={len(C)}")
    print("PASS: ordinary/modular distinction, Bose, cyclic gap, exact margin")


if __name__ == "__main__":
    run()
