"""Exact finite replay; explicit checks remain active under python -O."""
from itertools import combinations, combinations_with_replacement


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sidon_sums(A):
    pairs = list(combinations_with_replacement(A, 2))
    sums = {a + b: (a, b) for a, b in pairs}
    return sums if len(sums) == len(pairs) else None


def transport(A, sums, x, L, diffs):
    check(x not in A and L >= 0, "hole/cut")
    rows = {a: sums[x + a] for a in A if x + a in sums}
    P = set(rows)
    child_list = [z for c, d in rows.values() for z in {c, d}]
    C = set(child_list)
    check(len(C) == len(child_list), ("duplicate child", A, x))
    protected = P - C
    w = lambda a: max(a - x - L, 0)
    check(all(a - x not in diffs for a in protected),
          ("realized protected lag", A, x))
    loss = 0
    for a, (c, d) in rows.items():
        k = min(max(x - c, 0), w(d)) + min(max(x - d, 0), w(c))
        check(w(a) + k >= sum(w(z) for z in {c, d}), ("row", A, x))
        loss += k
    p = sum(map(w, protected))
    o = sum(map(w, C - P))
    check(p + loss >= o, ("transport", A, x, L))
    return p, o, loss, protected


def controls():
    for A, x, wanted in [((0, 1, 5, 7), 2, (3, 5, 2)),
                          ((0, 1, 3), 2, (0, 1, 1))]:
        S = sidon_sums(A)
        check(S is not None, "control Sidon")
        D = {a - b for a in A for b in A}
        check(transport(A, S, x, 0, D)[:3] == wanted, "control values")
    check(0 - 2 == 1 - 3, "incomplete enumeration falsifier")
    A = (0, 1, 2)
    check(sidon_sums(A) is None and 3 + 0 == 1 + 2 and 3 + 1 == 2 + 2,
          "non-Sidon control")


def replay(N=16):
    nsets = holes = cuts = packed = positive = strict = need_loss = 0
    for k in range(2, min(N + 2, 7)):
        for A in combinations(range(N + 1), k):
            S = sidon_sums(A)
            if S is None:
                continue
            nsets += 1
            D = {a - b for a in A for b in A}
            cache = {}
            for x in range(-1, N + 2):
                if x in A:
                    continue
                holes += 1
                for L in range(4):
                    p, o, loss, protected = transport(A, S, x, L, D)
                    cache[x, L] = p, o, loss, protected
                    cuts += 1
                    positive += o > loss
                    strict += p + loss > o
                    need_loss += o > p
            # Independent finite assembly of the fixed-shift corollary.
            # Choose short windows including both tiny and full spans.
            if N == 16 and A[-1] <= 12:
                for t in range(1, A[-1] - A[0] + 1):
                    if t in D:
                        continue
                    for W in sorted({1, 3, max(1, (A[-1]-A[0])//2),
                                     A[-1]-A[0]}):
                        B = [b for b in A if A[-1]-W <= b+t <= A[-1]]
                        for L in (0, 1, 2):
                            used = set()
                            net = 0
                            for b in B:
                                x = b+t
                                p, o, loss, protected = cache[x, L]
                                net += max(o-loss, 0)
                                for a in protected:
                                    d = a-x
                                    if d <= L:
                                        continue
                                    check(1 <= d <= W and d not in D,
                                          ("bad charge", A, x, d))
                                    check(d not in used, ("repeat charge", A, t, d))
                                    used.add(d)
                            charge = sum(d-L for d in used)
                            budget = sum(max(d-L, 0) for d in range(1, W+1)
                                         if d not in D)
                            check(net <= charge <= budget,
                                  ("packing", A, t, W, L))
                            packed += 1
    print(f"PASS sets={nsets} holes={holes} cuts={cuts} packed={packed} "
          f"positive={positive} strict={strict} cancellation_required={need_loss}")


if __name__ == "__main__":
    controls()
    replay()
