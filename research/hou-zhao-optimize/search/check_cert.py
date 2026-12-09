#!/usr/bin/env python3
"""Independent exact checker for Hou-Zhao-style kernel-boundary certificates.

Written from scratch from the definitions in arXiv:2607.01169v3, Section 2:

  * R kernels p^(r): symmetric probability vectors on {0..m-1}
  * mixing weights lambda_r >= 0, sum 1
  * boundary vectors w^(r) of length n = L*m (w_j = 1 for j >= n)
  * covering (2): for 0 <= q <= n: sum_r lambda_r * sum_i p_i^(r) * w_{q+i}^(r) >= 1
  * a = m * sum_r lambda_r * sum_i (p_i^(r))^2
  * b = 1 + 2 * ( (1/m) * sum_r lambda_r * sum_j (w_j^(r))^2 - L )
  * Theorem 2.1: if (2) holds and b > 0, then F(N) <= N^{1/2} + sqrt(a*b) N^{1/4} + O(1).

All checks are exact integer arithmetic (fractions.Fraction only for the
final a, b, gamma^2 assembly). Floating point is used only to print a decimal
approximation of sqrt(a*b).

Canonical certificate JSON format:
  {"R": int, "m": int, "L": int,
   "lambda_den": int, "lambda": [int, ...],          # lambda_r = lambda[r]/lambda_den
   "kernel_den": int, "kernels": [[int, ...], ...],  # p = kernels[r][i]/kernel_den
   "weight_den": int, "weights": [[int, ...], ...],  # w = weights[r][j]/weight_den
   "bound": [num, den]}                             # claim: sqrt(a*b) < num/den

Usage:
  python3 check_cert.py CERT.json [--hz-baseline HZDATA.json]
  --hz-baseline converts the Hou-Zhao baseline data file (integer tables as
  published in their certificate) into canonical form first.
"""
import json
import math
import sys
from fractions import Fraction as F


def hz_to_canonical(hz):
    R, m, L = hz["R"], hz["m"], hz["L"]
    n = L * m
    lam_den = hz["DL"]
    lam = list(hz["LAMBDA_INTS"])
    ker_den = hz["DP"]
    kernels = []
    for r in range(1, R + 1):
        if r == 2:  # uniform kernel
            kernels.append([ker_den // m] * m)
        else:
            half = hz["P_HALF_INTS"][str(r)]
            kernels.append(half + list(reversed(half)))
    # w = W_int/DQ + ETA = (W_int*ETA_den//DQ... ) -- use common denominator
    # ETA = 17/250000000000, DQ = 10^9; DQ divides ETA_den? 250000000000/10^9 = 250.
    eta_num, eta_den = hz["ETA"]
    dq = hz["DQ"]
    assert eta_den % dq == 0
    w_den = eta_den
    weights = []
    for r in range(1, R + 1):
        w = [(x * (eta_den // dq) + eta_num) for x in hz["W_INTS"][str(r)]]
        weights.append(w)
    return {"R": R, "m": m, "L": L, "lambda_den": lam_den, "lambda": lam,
            "kernel_den": ker_den, "kernels": kernels,
            "weight_den": w_den, "weights": weights,
            "bound": [9435, 10000],
            "note": "Hou-Zhao baseline, converted from published integer tables"}


def check(cert):
    R, m, L = cert["R"], cert["m"], cert["L"]
    n = L * m
    lam_den, lam = cert["lambda_den"], cert["lambda"]
    ker_den, kernels = cert["kernel_den"], cert["kernels"]
    w_den, weights = cert["weight_den"], cert["weights"]
    assert len(lam) == R and len(kernels) == R and len(weights) == R
    assert all(x > 0 for x in lam), "mixing weight not positive"
    assert sum(lam) == lam_den, f"mixing weights sum {sum(lam)} != {lam_den}"
    for r, p in enumerate(kernels):
        assert len(p) == m, f"kernel {r} wrong length"
        assert all(x >= 0 for x in p), f"kernel {r} negative entry"
        assert sum(p) == ker_den, f"kernel {r} does not sum to 1"
        assert p == list(reversed(p)), f"kernel {r} not symmetric"
    for r, w in enumerate(weights):
        assert len(w) == n, f"boundary vector {r} wrong length"

    # Covering inequalities in integers: S_q >= lam_den*ker_den*w_den.
    target = lam_den * ker_den * w_den
    slacks = []
    for q in range(n + 1):
        s = 0
        for r in range(R):
            p = kernels[r]
            w = weights[r]
            lr = lam[r]
            inner = 0
            # i ranges over 0..m-1; tail value is w_den (=1) when q+i >= n
            for i in range(m):
                j = q + i
                wij = w[j] if j < n else w_den
                inner += p[i] * wij
            s += lr * inner
        slacks.append(s - target)
    min_slack = min(slacks)
    assert min_slack >= 0, f"covering inequality fails: min slack {min_slack}"
    assert slacks[n] == 0, "final covering inequality is not equality"
    pos = [(s, q) for q, s in enumerate(slacks) if s > 0]
    least_pos, least_idx = min(pos)

    # a = m * sum_r lam_r * sum_i p_i^2 / (lam_den * ker_den^2)
    a_num = m * sum(lam[r] * sum(x * x for x in kernels[r]) for r in range(R))
    a_den = lam_den * ker_den * ker_den
    a = F(a_num, a_den)
    # b = 1 + 2*((sum_r lam_r * sum_j w_j^2)/(m*lam_den*w_den^2) - L)
    b_num = sum(lam[r] * sum(x * x for x in weights[r]) for r in range(R))
    b = F(1) + 2 * (F(b_num, m * lam_den * w_den * w_den) - L)
    assert b > 0, "b not positive"
    g2 = a * b
    bound = F(*cert["bound"])
    return {
        "R": R, "m": m, "L": L, "n": n,
        "min_slack_q": min(range(n + 1), key=lambda q: slacks[q]),
        "min_slack_over_target": F(min_slack, target),
        "least_positive_slack_q": least_idx,
        "least_positive_slack_over_target": F(least_pos, target),
        "a": a, "b": b, "gamma_sq": g2,
        "gamma": math.sqrt(float(g2)),
        "bound": bound, "beats_bound": g2 < bound * bound,
        "slacks": slacks, "target": target,
    }


def main():
    if len(sys.argv) >= 3 and sys.argv[1] == "--hz-baseline":
        hz = json.loads(open(sys.argv[2]).read())
        cert = hz_to_canonical(hz)
    elif len(sys.argv) >= 2:
        cert = json.loads(open(sys.argv[1]).read())
    else:
        raise SystemExit("usage: check_cert.py CERT.json | "
                         "check_cert.py --hz-baseline HZDATA.json")
    res = check(cert)
    print(f"R={res['R']} m={res['m']} L={res['L']} n={res['n']}")
    print(f"min slack: q={res['min_slack_q']} value={res['min_slack_over_target']} "
          f"(float {float(res['min_slack_over_target']):.3e})")
    print(f"least positive slack: q={res['least_positive_slack_q']} "
          f"value={res['least_positive_slack_over_target']}")
    print(f"a = {res['a']}")
    print(f"b = {res['b']}")
    print(f"gamma^2 = {res['gamma_sq']}")
    print(f"gamma = {res['gamma']:.15f}")
    print(f"bound = {float(res['bound']):.10f}  beats_bound = {res['beats_bound']}")
    if "EXPECTED_A" in cert:
        print("note: bound comparison only; expected a/b checked separately")
    return res


if __name__ == "__main__":
    main()
