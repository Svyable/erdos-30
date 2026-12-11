#!/usr/bin/env python3
"""Exact-rational finite checks for the model-B implication proof.

Computational evidence for the INDEX arithmetic only (not a proof):
for asymmetric kernels p (p != reflected p), wL != wR, several (m,L,R,h,N)
with N >= 2*L*H, verify exactly (fractions.Fraction):

 1. Covering identity, case 1 (x <= N-LH-1):
      S(x) = (1 - t/h) L_q + (t/h) L_{q+1},  x = qh + t.
 2. Covering identity, case 2 (x >= N-LH):
      S(x) = ((h-t)/h) R_q + (t/h) R_{q+1},  N-1-x = qh + t, q <= n-1,
    where R_q uses the REFLECTED kernel against wR (pinned model B).
 3. Q-norm identity: sum_r lam_r ||Q_r||^2 = N + b*H - 1 with pinned b.
 4. Energy inequality on Sidon sets A: sum_r lam_r ||u_r||^2 <= 1 + a(k-1)/H.
 5. Symmetric recovery: p symmetric, wL=wR=w  =>  b = 1 + 2((1/m)sum lam
    sum w^2 - L).

Q is anchored as in MODEL-B-IMPLICATION.md section 3. Data are exact
rationals, deliberately asymmetric; covering hypotheses are NOT assumed
(identities 1-3 hold for arbitrary data, which is the point: the pinned
families are exactly what the computation produces).
"""
from fractions import Fraction
import itertools
import random
import sys

random.seed(2147)


def rand_prob(m):
    xs = [Fraction(random.randint(0, 5)) for _ in range(m)]
    if sum(xs) == 0:
        xs[0] = Fraction(1)
    s = sum(xs)
    return [x / s for x in xs]


def rand_w(n):
    return [Fraction(random.randint(-3, 6), random.choice([1, 2, 3]))
            for _ in range(n)]


def ext(w, j):
    return w[j] if j < len(w) else Fraction(1)


def check_instance(m, L, R, h, N, symmetric=False):
    n = L * m
    H = m * h
    assert N >= 2 * L * H, (m, L, h, N)
    lam_raw = [Fraction(random.randint(0, 4)) for _ in range(R)]
    if sum(lam_raw) == 0:
        lam_raw[0] = Fraction(1)
    lam = [x / sum(lam_raw) for x in lam_raw]
    p = []
    for _ in range(R):
        pr = rand_prob(m)
        if symmetric:
            pr = [(pr[i] + pr[m - 1 - i]) / 2 for i in range(m)]
        p.append(pr)
    wL = [rand_w(n) for _ in range(R)]
    wR = [list(wL[r]) if symmetric else rand_w(n) for r in range(R)]
    tilde = [[p[r][m - 1 - i] for i in range(m)] for r in range(R)]

    a = m * sum(lam[r] * sum(p[r][i] ** 2 for i in range(m)) for r in range(R))
    b = 1 + Fraction(1, m) * sum(
        lam[r] * (sum(wL[r][j] ** 2 - 1 for j in range(n))
                  + sum(wR[r][j] ** 2 - 1 for j in range(n)))
        for r in range(R))

    def Lq(q):
        return sum(lam[r] * sum(p[r][i] * ext(wL[r], q + i)
                                for i in range(m)) for r in range(R))

    def Rq(q):
        return sum(lam[r] * sum(tilde[r][i] * ext(wR[r], q + i)
                                for i in range(m)) for r in range(R))

    def K(r, s):
        return p[r][s // h] / h if 0 <= s < H else Fraction(0)

    def Q(r, y):
        if y < L * H:
            return ext(wL[r], y // h)
        d = N + H - 2 - y
        if d < L * H:
            return ext(wR[r], d // h)
        return Fraction(1)

    # 1+2: covering identities for every x
    for x in range(N):
        S = sum(lam[r] * sum(K(r, s) * Q(r, x + s) for s in range(H))
                for r in range(R))
        if x <= N - L * H - 1:
            q, t = divmod(x, h)
            expect = (1 - Fraction(t, h)) * Lq(q) + Fraction(t, h) * Lq(q + 1)
            assert S == expect, ("case1", m, L, R, h, N, x, S, expect)
        else:
            xp = N - 1 - x
            q, t = divmod(xp, h)
            assert q <= n - 1, ("q-range", q, n)
            expect = Fraction(h - t, h) * Rq(q) + Fraction(t, h) * Rq(q + 1)
            assert S == expect, ("case2", m, L, R, h, N, x, S, expect)

    # 3: Q-norm identity
    lhs = sum(lam[r] * sum(Q(r, y) ** 2 for y in range(N + H - 1))
              for r in range(R))
    assert lhs == N + b * H - 1, ("norm", lhs, N + b * H - 1)

    # 5: symmetric recovery of factor 2
    if symmetric:
        b_sym = 1 + 2 * (Fraction(1, m) * sum(
            lam[r] * sum(wL[r][j] ** 2 for j in range(n)) for r in range(R)) - L)
        assert b == b_sym, ("b-recovery", b, b_sym)

    # 4: energy on Sidon sets (brute force small N subsets via known sets:
    # use greedy Sidon subsets of [0,N) from random starts)
    for trial in range(3):
        A = []
        diffs = set()
        order = list(range(N))
        random.shuffle(order)
        for x in order:
            new = [abs(x - y) for y in A]
            if all(d not in diffs for d in new) and len(set(new)) == len(new):
                A.append(x)
                diffs.update(new)
        k = len(A)
        energy = Fraction(0)
        for r in range(R):
            u = [sum(K(r, y - x) for x in A) for y in range(N + H - 1)]
            energy += lam[r] * sum(v * v for v in u)
        assert energy <= 1 + a * (k - 1) / H, ("energy", energy, k)
    return a, b


def main():
    count = 0
    for (m, L, R, h) in itertools.product([1, 2, 3, 4, 5], [1, 2, 3],
                                          [1, 2, 3], [1, 2, 3, 4]):
        H = m * h
        for N in [2 * L * H, 2 * L * H + 1, 3 * L * H + 5]:
            check_instance(m, L, R, h, N)
            check_instance(m, L, R, h, N, symmetric=True)
            count += 2
    # one larger asymmetric instance
    check_instance(8, 4, 3, 5, 2 * 4 * 40 + 123)
    count += 1
    print(f"OK: {count} exact-rational instances; covering identities "
          f"(both cases, all x), Q-norm identity, energy inequality, "
          f"symmetric b-recovery all exact.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
