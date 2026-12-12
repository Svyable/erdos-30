#!/usr/bin/env python3
"""Rationalize a float kernel-boundary system into an exact certificate.

Steps (paper Sec. 3.5 + Lemma 3.2):
  1. Round mixing weights to denominator DL (largest-remainder, sum exact).
  2. Round symmetric kernel halves to denominator DP (half-sum exact, mirrored).
  3. Re-solve the boundary QP in floating point for the rounded (lambda, p).
  4. Round boundary vectors to denominator W_DEN.
  5. Exact eta-repair: eta = max(0, max_{q<n, rho_q>0} (1-M(q))/rho_q),
     rounded UP to a multiple of 1/ETA_DEN; add eta to every w_j (j<n).
  6. Emit canonical certificate JSON (see check_cert.py) and verify it.
"""
import json
import math
import sys
from fractions import Fraction as F
import numpy as np
from optimize import solve_boundary

DL = 10 ** 8
DP = 10 ** 12
W_DEN = 10 ** 12
ETA_DEN = 10 ** 12


def round_lambda(lam):
    scaled = np.array(lam, dtype=float) * DL
    ints = np.floor(scaled).astype(int)
    resid = DL - ints.sum()
    order = np.argsort(-(scaled - ints))
    for k in range(int(resid)):
        ints[order[k % len(ints)]] += 1
    assert ints.sum() == DL and np.all(ints > 0)
    return ints.tolist()


def round_kernel(p):
    m = len(p)
    h = m // 2
    half = np.array(p[:h], dtype=float) * DP
    ints = np.floor(half).astype(int)
    target = DP // 2
    resid = target - ints.sum()
    order = np.argsort(-(half - ints))
    i = 0
    while resid > 0:
        ints[order[i % h]] += 1
        resid -= 1
        i += 1
    while resid < 0:
        j = order[i % h]
        if ints[j] > 0:
            ints[j] -= 1
            resid += 1
        i += 1
    assert ints.sum() == target
    full = ints.tolist() + ints[::-1].tolist()
    assert sum(full) == DP
    return full


def eta_repair(lam_ints, kernels_ints, w_ints, m, L):
    """Exact repair. Returns (w_final_ints, w_den, eta_fraction).
    All arithmetic in integers/Fractions; w_j = w_ints[r][j]/W_DEN."""
    R = len(lam_ints)
    n = L * m
    # M(q) and rho_q as Fractions with denominator DL*DP*W_DEN.
    den = DL * DP * W_DEN
    worst = F(0)
    worst_q = None
    for q in range(n):
        M_num = 0
        rho_num = 0
        for r in range(R):
            p = kernels_ints[r]
            w = w_ints[r]
            lr = lam_ints[r]
            inner_M = 0
            inner_rho = 0
            for i in range(m):
                j = q + i
                if j < n:
                    inner_M += p[i] * w[j]
                    inner_rho += p[i]
                else:
                    inner_M += p[i] * W_DEN
            M_num += lr * inner_M
            rho_num += lr * inner_rho
        # M(q) = M_num/den ; rho_q = rho_num/(DL*DP) ; need M + eta*rho >= 1
        # deficit = 1 - M_num/den = (den - M_num)/den
        if M_num < den:
            eta_q = F(den - M_num, den) / F(rho_num, DL * DP)
            if eta_q > worst:
                worst = eta_q
                worst_q = q
    eta = F(0)
    if worst > 0:
        eta = F(math.ceil(worst * ETA_DEN), ETA_DEN)
    # w_final denominator: lcm(W_DEN, ETA_DEN) = 10^12 (both divide it)
    assert W_DEN == ETA_DEN == 10 ** 12
    eta_num = eta.numerator * (10 ** 12 // eta.denominator)
    w_final = [[x + eta_num for x in w] for w in w_ints]
    return w_final, 10 ** 12, eta, worst_q, worst


def rationalize(in_path, out_path, bound):
    d = json.load(open(in_path))
    R, m, L = d["R"], d["m"], d["L"]
    kernels_f = [np.array(p) for p in d["kernels"]]
    lam_f = np.array(d["lambdas"])
    lam_ints = round_lambda(lam_f)
    kernels_ints = [round_kernel(p) for p in kernels_f]
    lam_r = np.array(lam_ints, dtype=float) / DL
    kern_r = [np.array(p, dtype=float) / DP for p in kernels_ints]
    res = solve_boundary(kern_r, lam_r, L)
    print(f"rounded float re-solve: gamma={res['gamma']:.12f} "
          f"a={res['a']:.12f} b={res['b']:.12f} slack_min={res['slack_min']:.2e}")
    w_ints = [[int(round(x * W_DEN)) for x in w] for w in res["w"]]
    w_final, w_den, eta, wq, worst = eta_repair(lam_ints, kernels_ints, w_ints, m, L)
    print(f"eta repair: eta={eta} (~{float(eta):.3e}) worst q={wq} "
          f"raw worst eta={float(worst):.3e}")
    cert = {"R": R, "m": m, "L": L,
            "lambda_den": DL, "lambda": lam_ints,
            "kernel_den": DP, "kernels": kernels_ints,
            "weight_den": w_den, "weights": w_final,
            "bound": bound,
            "note": f"rationalized from {in_path}; float gamma {d['gamma']:.12f}"}
    json.dump(cert, open(out_path, "w"), indent=1)
    print("wrote", out_path)
    return cert


if __name__ == "__main__":
    in_path, out_path = sys.argv[1], sys.argv[2]
    bound = [int(x) for x in sys.argv[3].split("/")] if len(sys.argv) > 3 else [94325, 100000]
    rationalize(in_path, out_path, bound)
