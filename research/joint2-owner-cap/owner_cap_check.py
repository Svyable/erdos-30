"""Exact computation: Joint2 owner-location cap (clustered argmaxima).

Checks, all exact integer arithmetic (Sidon asserted):
 1. Owner-map budget: J_mid + r*|far_r| <= B for r = 1,2,3 and the
    optimal r in 1..20, endpoint and all-A anchors, Bose-Chowla
    p=199/401 + greedy m=80, W = N^(3/4).  ownerBudget = B - r*|far|
    and its gain over B are printed.  This budget depends on the
    owner map; it is NOT an a priori budget (see OWNER-CAP.md).
 2. Near-argmax owners (location gap < r): count, distinct left
    endpoints, max left degree (sharing), left-endpoint range H.
    Cross-cap diagnostic with C = L (left endpoint cluster):
    |C| * distinctNearLefts <= D + H + 1 asserted when separated,
    and the cap (D+H+1)//|C| printed against the actual near count:
    the proved cap is vacuous at these scales and distinctness
    fails (degree > 1), so the dichotomy hypotheses do not flip B.
 3. Matching cap: greedy matchings of clustered owners (lags > H)
    satisfy |P|^2 <= H + W; falsifier control: the full owner block
    (shared endpoints allowed) exceeds sqrt(H+W), so endpoint
    distinctness in matching_owner_cap is essential.
 4. Exhaustive positive controls: every Sidon subset of [0,11],
    W=6: far/near budget for r=0..4 (r=0 boundary: far = all
    owners; large r boundary: far empty), crossCap for all
    separated cluster pairs C,X subseteq A, matching cap for all
    matchings in every left block.  CrossCap equality boundary
    case A={0,2,3}, C={0}, X={2,3}: |C||X| = D+H+1 = 2.
 5. Homometric control: identical lag multisets, anchored counts
    and far counts differ (location sensitivity retained).
Reading (evidence only, no rate/delta/coefficient claimed):
OWNER-CAP.md.  Lean: OwnerCap.lean.
"""
import bisect, math
if not __debug__:
    raise SystemExit('run without -O: assertions are the checks')
from collections import Counter
from itertools import combinations

def bose_chowla(p):
    for a in range(p):
        for b in range(1, p):
            if all((x * x + a * x + b) % p for x in range(p)):
                break
        else:
            continue
        break
    def mul(u, v):
        return ((u[0] * v[0] - u[1] * v[1] * b) % p,
                (u[0] * v[1] + u[1] * v[0] - u[1] * v[1] * a) % p)
    M = p * p - 1
    fac = []; m = M; d = 2
    while d * d <= m:
        if m % d == 0:
            fac.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        fac.append(m)
    def pw(u, e):
        r = (1, 0)
        while e:
            if e & 1:
                r = mul(r, u)
            u = mul(u, u); e >>= 1
        return r
    theta = None
    for x in range(p):
        for y in range(p):
            u = (x, y)
            if u == (0, 0):
                continue
            if all(pw(u, M // q) != (1, 0) for q in fac):
                theta = u; break
        if theta:
            break
    log = {}; cur = (1, 0)
    for e in range(M):
        log[cur] = e; cur = mul(cur, theta)
    return sorted(log[((theta[0] + i) % p, theta[1])] for i in range(p))


def greedy(m):
    A = []; diffs = set(); x = 0
    while len(A) < m:
        if all((x - a) not in diffs for a in A):
            for a in A:
                diffs.add(x - a)
            A.append(x)
        x += 1
    return A


def check_sidon(A, label):
    ds = [y - x for x, y in combinations(A, 2)]
    assert len(ds) == len(set(ds)), label


def max_mults(S, W):
    S = sorted(set(S)); n = len(S)
    min_span = [0] * (n + 1); min_span[0] = -10**18
    for k in range(1, n + 1):
        min_span[k] = min(S[i + k - 1] - S[i] for i in range(n - k + 1))
    out = {}; k = n
    for d in range(1, W + 1):
        while k > 0 and min_span[k] > W - d:
            k -= 1
        out[d] = k
    return out


rows = []
for label, A in [("bose-chowla p=199", bose_chowla(199)),
                 ("bose-chowla p=401", bose_chowla(401)),
                 ("greedy m=80", greedy(80))]:
    check_sidon(A, label)
    N = max(A); X = int(round(N ** 0.75 / 2)); W = int(round(N ** 0.75))
    L = [a for a in A if a <= X]; R = [a for a in A if a >= N - X]
    Mset = set(A) - set(L) - set(R)
    spent = {y - x for C in (L, R) for x, y in combinations(C, 2)
             if y - x <= W}
    owners = [(x, y) for x, y in combinations(A, 2)
              if y - x <= W and (x in Mset or y in Mset)]
    for name, S in [("endpoint-pt", sorted(set(L + [r - W for r in R]))),
                    ("all-A", A)]:
        Md = max_mults(S, W)
        B = sum(Md[d] for d in range(1, W + 1) if d not in spent)
        def mu(x, y, S=S):
            return bisect.bisect_right(S, x) - bisect.bisect_left(S, y - W)
        J = sum(mu(x, y) for x, y in owners)
        gaps = [Md[y - x] - mu(x, y) for x, y in owners]
        assert all(g >= 0 for g in gaps)
        cand = []
        for r in range(1, 21):
            far = sum(1 for g in gaps if g >= r)
            assert J + r * far <= B, (label, name, r)
            cand.append((B - r * far, r, far))
        Bj, rbest, farbest = min(cand)
        for r in (1, 2, 3, rbest):
            far = sum(1 for g in gaps if g >= r)
            near = [(x, y) for (x, y), g in zip(owners, gaps) if g < r]
            xs = [x for x, y in near]
            distinct = len(set(xs))
            maxdeg = max(Counter(xs).values()) if xs else 0
            Hrange = (max(xs) - min(xs)) if xs else 0
            # cross-cap diagnostic, C = L below near lefts when separated
            D = max(L) - min(L)
            separated = bool(xs) and max(L) < min(xs)
            cap = (D + Hrange + 1) // len(L) if L else None
            if separated:
                assert len(L) * distinct <= D + Hrange + 1
            row = dict(label=label, anchors=name, W=W, r=r, J=J, B=B,
                       far=far, ownerBudget=B - r * far,
                       gain=round(B / (B - r * far), 3) if B > r * far else None,
                       near=len(near), nearDistinctLeft=distinct,
                       nearMaxDegree=maxdeg, nearHrange=Hrange,
                       crossCapBoundOnDistinct=cap,
                       separated=separated)
            rows.append(row); print(row)
        # matching cap + shared-endpoint falsifier, blocks of width H
        H = W // 4
        blocks = {}
        for x, y in owners:
            if y - x > H:
                blocks.setdefault(x // H, []).append((x, y))
        max_match = 0; max_block = 0
        for ps in blocks.values():
            usedx, usedy, k = set(), set(), 0
            for x, y in ps:
                if x not in usedx and y not in usedy:
                    usedx.add(x); usedy.add(y); k += 1
            assert k * k <= H + W, (label, name, k, H, W)
            max_match = max(max_match, k)
            max_block = max(max_block, len(ps))
        falsifier = max_block * max_block > H + W
        row = dict(label=label, anchors=name, kind="matching", H=H,
                   maxGreedyMatching=max_match,
                   matchingCapFloor=int(math.isqrt(H + W)),
                   maxBlockOwnersSharedEndpoints=max_block,
                   sharedEndpointFalsifier=falsifier)
        rows.append(row); print(row)
        assert falsifier, (label, name, "expected shared-endpoint falsifier")

# --- exhaustive positive controls on [0,11] ---
def all_matchings(ps):
    # yield all matchings (distinct left and right) as lists
    if not ps:
        yield []
        return
    first, rest = ps[0], ps[1:]
    yield from all_matchings(rest)
    for m in all_matchings([p for p in rest
                             if p[0] != first[0] and p[1] != first[1]]):
        yield [first] + m

n_sidon = 0
for mask in range(1 << 12):
    A = [i for i in range(12) if mask >> i & 1]
    ds = [y - x for x, y in combinations(A, 2)]
    if len(ds) != len(set(ds)):
        continue
    n_sidon += 1
    W = 6
    L = [a for a in A if a <= 2]; R = [a for a in A if a >= 9]
    Mset = set(A) - set(L) - set(R)
    spent = {y - x for C in (L, R) for x, y in combinations(C, 2)
             if y - x <= W}
    owners = [(x, y) for x, y in combinations(A, 2)
              if y - x <= W and (x in Mset or y in Mset)]
    for S in (A, sorted(set(L + [r - W for r in R]))):
        if not S:
            continue
        Md = max_mults(S, W)
        B = sum(Md[d] for d in range(1, W + 1) if d not in spent)
        def mu(x, y, S=S):
            return bisect.bisect_right(S, x) - bisect.bisect_left(S, y - W)
        J = sum(mu(x, y) for x, y in owners)
        gaps = [Md[y - x] - mu(x, y) for x, y in owners]
        for r in range(0, 6):
            far = sum(1 for g in gaps if g >= r) if r else len(owners)
            # r=0: far defined by mu+0<=Md, i.e. all owners; formula J<=B
            assert J + r * far <= B, (A, S, r)
        assert sum(1 for g in gaps if g >= 100) == 0  # large-r boundary
    # crossCap: all separated C,X subseteq A
    subs = [list(c) for k in range(len(A) + 1)
            for c in combinations(A, k) if c]
    for C in subs:
        for Xs in subs:
            if max(C) < min(Xs):
                D = max(C) - min(C); H = max(Xs) - min(Xs)
                assert len(C) * len(Xs) <= D + H + 1, (A, C, Xs)
    # matching cap: all matchings in each left block, lags > H
    short = [(x, y) for x, y in combinations(A, 2) if y - x <= W]
    for H in range(0, 6):
        blocks = {}
        for x, y in short:
            if y - x > H:
                blocks.setdefault(x // max(H, 1) if H else x, []).append((x, y))
        for ps in blocks.values():
            # restrict to a genuine interval of length H
            lo = min(x for x, y in ps)
            ps = [(x, y) for x, y in ps if x <= lo + H]
            for m in all_matchings(ps):
                assert len(m) * len(m) <= H + W, (A, H, m)
print(f"exhaustive controls passed on {n_sidon} Sidon subsets of [0,11]")

# crossCap equality boundary
A = [0, 2, 3]; check_sidon(A, "boundary")
assert len([0]) * len([2, 3]) == (0 - 0) + (3 - 2) + 1 == 2
print("crossCap equality boundary A={0,2,3} C={0} X={2,3}: 2 = D+H+1")

# homometric control: identical lags, location-sensitive counts differ
exA, exB = [0, 1, 4, 10, 12, 17], [0, 1, 8, 11, 13, 17]
check_sidon(exA, "exA"); check_sidon(exB, "exB")
assert sorted(y - x for x, y in combinations(exA, 2)) == \
       sorted(y - x for x, y in combinations(exB, 2))
def anchored(A, S, W):
    return sum(1 for s in S for x, y in combinations(A, 2)
               if s <= x and y <= s + W)
ja, jb = anchored(exA, [0, 13], 4), anchored(exB, [0, 13], 4)
assert ja != jb, (ja, jb)
print(f"homometric anchored counts differ: {ja} != {jb} "
      "(identical lag multisets)")
print("all owner-cap checks passed")
