"""Hybrid test: does ETSSE/window-variance beat Hou-Zhao's crude energy bound?

HZ Lemma 2.1 step 1 (energy upper bound):
  ||u_r||^2 = k*C_r(0) + 2*sum_{d in Delta(A)} C_r(d)
            <= k*C_r(0) + (1 - C_r(0))          [crude: sum_{d!=0} C_r(d) = (1-C0)/2]
            = 1 + (k-1)*C_r(0)
The crude step uses only: differences distinct (Sidon) + sum_d C(d) = 1.
It is saturated iff Delta(A) contains (nearly) all of [1, H).
A variance-sensitive (ETSSE) replacement would need a uniform bound
  2*sum_{d in Delta} C(d) <= rho*(1-C0)  with rho < 1 for ALL Sidon A, k~sqrt(N).
rho below is that saturation ratio, computed exactly for real Sidon sets
(Singer perfect difference sets = the extremal/uniform case, greedy sets,
quadratic Chowla sets), using the published HZ certificate kernels.
Also reports window variance V and the small-difference count N_H.
"""
import json, math, random
from fractions import Fraction

D = json.load(open('hz_baseline_data.json (sibling optimize track; copy alongside before running)'))
R, m = D['R'], D['m']
DL, DP = D['DL'], D['DP']
lam = [Fraction(x, DL) for x in D['LAMBDA_INTS']]
# kernels: symmetric p, half given (16 entries) except kernel 2 uniform
kernels = []
for r in range(1, R + 1):
    if str(r) in D['P_HALF_INTS']:
        half = [Fraction(x, DP) for x in D['P_HALF_INTS'][str(r)]]
        p = half + half[::-1]
    else:  # kernel 2 uniform
        p = [Fraction(1, m)] * m
    assert len(p) == m and sum(p) == 1, (r, len(p), sum(p))
    kernels.append(p)

def autocorr(p, h):
    """C(d) for block kernel K_s = p_i/h on block i, s=0..H-1, H=m*h.
    Returns dict d -> C(d) for d in [0, H). C(d) = sum_s K_s K_{s+d}."""
    H = m * h
    K = []
    for i, pi in enumerate(p):
        K.extend([pi / h] * h)
    C = {}
    for d in range(H):
        s = sum(K[i] * K[i + d] for i in range(H - d))
        C[d] = s
    return C

def avg_autocorr(h):
    """lambda-averaged C(d) as floats."""
    Cs = [autocorr(p, h) for p in kernels]
    H = m * h
    return [float(sum(lam[r] * Cs[r][d] for r in range(R))) for d in range(H)]

def is_sidon(A):
    s = set()
    A = sorted(A)
    for i, a in enumerate(A):
        for b in A[i:]:
            if a + b in s:
                return False
            s.add(a + b)
    return True

def greedy_sidon(N, seed=0):
    rnd = random.Random(seed)
    order = list(range(N))
    rnd.shuffle(order)
    A, sums = [], set()
    for x in order:
        if all(x + a not in sums for a in A + [x]):
            A.append(x)
            for a in A:
                sums.add(x + a)
    return sorted(A)

def chowla(p):
    # Bose: a_i = 2p*i + (i^2 mod p); spacing 2p kills carries, so
    # a_i+a_j determines (i+j, i^2+j^2 mod p), hence {i,j}. Sidon in [0,2p^2).
    return sorted(2 * p * i + (i * i) % p for i in range(p))

def singer_gf(q):
    """Singer perfect difference set in Z_N, N=q^2+q+1, q prime.
    GF(q^3) = F_q[x]/(f), f irreducible cubic; g primitive; the set
    {i mod N : Tr(g^i)=0} is a (N, q+1, 1) difference set. Self-checked."""
    N = q * q + q + 1
    # find irreducible cubic x^3 + a x + b over F_q
    def poly_mod(a, b, x):
        # coefficients of x^3+a x+b ; reduce powers >=3 using x^3 = -a x - b
        # represent element as (c0,c1,c2) for c0+c1 x+c2 x^2
        return a, b
    def mul(u, v, a, b):
        c = [0]*5
        for i in range(3):
            for j in range(3):
                c[i+j] = (c[i+j] + u[i]*v[j]) % q
        # reduce x^3 -> -a x - b ; x^4 = x*x^3 -> -a x^2 - b x
        for deg in (4, 3):
            coef = c[deg]
            if coef:
                if deg == 3:
                    c[0] = (c[0] - coef*b) % q; c[1] = (c[1] - coef*a) % q
                else:
                    c[1] = (c[1] - coef*b) % q; c[2] = (c[2] - coef*a) % q
                c[deg] = 0
        return tuple(c[:3])
    def pw(u, e, a, b):
        r = (1, 0, 0)
        while e:
            if e & 1: r = mul(r, u, a, b)
            u = mul(u, u, a, b); e >>= 1
        return r
    def is_irred(a, b):
        # x^3+ax+b irreducible iff no root in F_q and not... cubic: no root <=> irreducible
        return all((x**3 + a*x + b) % q != 0 for x in range(q))
    f = next((a, b) for a in range(q) for b in range(q) if is_irred(a, b))
    a, b = f
    # find primitive element: order q^3-1
    order = q**3 - 1
    facs = set()
    n = order
    d = 2
    tmp = n
    primes = set()
    while d*d <= tmp:
        if tmp % d == 0:
            primes.add(d)
            while tmp % d == 0: tmp //= d
        d += 1
    if tmp > 1: primes.add(tmp)
    g = None
    for c0 in range(q):
        for c1 in range(q):
            for c2 in range(q):
                if (c0, c1, c2) == (0, 0, 0): continue
                u = (c0, c1, c2)
                if all(pw(u, order // pr, a, b) != (1, 0, 0) for pr in primes):
                    g = u; break
            if g: break
        if g: break
    assert g is not None
    # trace Tr(y) = y + y^q + y^{q^2}; y = g^i ; coefficient: Tr is F_q-linear,
    # Tr(1),Tr(x),Tr(x^2) computable; here compute directly per power.
    def tr(y):
        t = [0, 0, 0]
        z = y
        for _ in range(3):
            for i in range(3): t[i] = (t[i] + z[i]) % q
            z = pw(z, q, a, b)
        return t  # trace lies in F_q, i.e. (t0,0,0)
    S = set()
    y = (1, 0, 0)
    for i in range(N):
        if tr(y)[0] == 0 and tr(y)[1] == 0 and tr(y)[2] == 0:
            S.add(i)
        y = mul(y, g, a, b)
    A = sorted(S)
    assert len(A) == q + 1, (q, len(A))
    assert singer_small(q, A), (q, A)
    return A

def singer_small(q, A):
    # verify perfect difference set mod N=q^2+q+1
    N = q * q + q + 1
    diffs = {}
    for a in A:
        for b in A:
            if a != b:
                diffs[(a - b) % N] = diffs.get((a - b) % N, 0) + 1
    return all(diffs.get(d, 0) == 1 for d in range(1, N))

def window_var(A, T):
    Aset = set(A)
    mn, mx = min(A), max(A)
    diam = mx - mn
    k = len(A)
    mean = k * T / (T + diam)
    V = 0.0
    for i in range(mn + 1, mx + T + 1):
        cnt = sum(1 for x in range(i - T, i) if x in Aset)
        V += (cnt - mean) ** 2
    return V, mean, diam

def analyze(name, A, h):
    A = sorted(A)
    N = max(A) + 1
    k = len(A)
    assert is_sidon(A), name
    H = m * h
    C = avg_autocorr(h)
    C0 = C[0]
    Delta = set()
    for i, a in enumerate(A):
        for b in A[i + 1:]:
            Delta.add(b - a)
    s = sum(C[d] for d in Delta if d < H)
    rho = 2 * s / (1 - C0) if C0 < 1 else float('nan')
    energy = k * C0 + 2 * s
    crude = 1 + (k - 1) * C0
    NH = sum(1 for d in Delta if d <= H)
    unif = k * (k - 1) / 2 * H / N  # expected #diffs <= H if uniform over [1,N]
    V, mean, diam = window_var(A, H)
    print(f"{name}: N={N} k={k} H={H} C0={C0:.4f} rho={rho:.3f} "
          f"E={energy:.3f} crude={crude:.3f} N_H={NH}/{H} unif~{unif:.0f} "
          f"V={V:.1f} V/k^2.5={V/k**2.5:.3f} diam={diam} k^2={k*k}")
    return rho

# --- Singer perfect difference sets (verify property in-code) ---
for q, A in [(2, [0, 1, 3]), (3, [0, 1, 3, 9]), (4, [0, 1, 4, 14, 16]),
             (5, [0, 1, 4, 10, 12, 17])]:
    assert singer_small(q, A), (q, A)
    analyze(f"Singer q={q}", A, h=1)

# --- Singer via GF(q^3), HZ regime H ~ N^{3/4} << N ---
for q in [17, 19, 23]:
    A = singer_gf(q)
    N = q * q + q + 1
    h = max(1, round(N ** 0.75 / m))
    analyze(f"SingerGF q={q}", A, h=h)

# --- Chowla quadratic Sidon sets ---
for p in [11, 29, 43, 101]:
    A = chowla(p)
    N = 2 * p * p
    h = max(1, round(N ** 0.75 / m))
    analyze(f"Chowla p={p}", A, h=h)

# --- Greedy Sidon sets at HZ scale ---
for N, seed in [(500, 1), (2000, 2)]:
    A = greedy_sidon(N, seed)
    h = max(1, round(N ** 0.75 / m))
    analyze(f"Greedy N={N} s={seed}", A, h=h)
