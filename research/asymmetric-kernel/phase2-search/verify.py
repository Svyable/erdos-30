"""Independent exact verifier for model-B certificates.

Cert format (JSON):
  {model:"B", m, L, R, lambda_den, lambda:[int], kernel_den,
   kernels:[[int] x m] x R, weight_den,
   weights_L:[[int] x n] x R, weights_R:[[int] x n] x R}   n = L*m
All values are numerators over the stated denominators.  Checks, in exact
integer/Fraction arithmetic only (no floats except final decimal display):
  lambda >= 0, sum lambda = 1; kernels >= 0, each row sums to 1;
  covering on BOTH sides for q = 0..n:
    sum_r lam_r C_q(p^(r), wL^(r)) >= 1,
    sum_r lam_r C_q(ptilde^(r), wR^(r)) >= 1   (w extended by 1 past n);
  a = m sum_r lam_r ||p^(r)||^2;
  b = 1 + (1/m) sum_r lam_r [(||wL^(r)||^2 - n) + (||wR^(r)||^2 - n)] > 0;
  ab compared exactly against 8/9  (gamma < 2*sqrt(2)/3  <=>  ab < 8/9).
Usage: python3 verify.py cert.json [cert2.json ...]
"""
import json, sys
from fractions import Fraction

import numpy as np


def covering_numerators(cert, side):
    """Integer numerators of covering values over D=lambda_den*kernel_den*weight_den,
    for q=0..n. side in {"L","R"} (R uses reflected kernels)."""
    m, L, R = cert["m"], cert["L"], cert["R"]
    n = L * m
    wd = cert["weight_den"]
    total = np.zeros(n + 1, dtype=object)
    for r in range(R):
        P = cert["kernels"][r][::-1] if side == "R" else cert["kernels"][r]
        W = cert["weights_L" if side == "L" else "weights_R"][r]
        Wext = np.array(list(W) + [wd] * m, dtype=object)
        Parr = np.array(P, dtype=object)
        seq = np.correlate(Wext, Parr, "valid")  # seq[q]=sum_i P_i Wext[q+i]
        total += cert["lambda"][r] * seq[: n + 1]
    return total


def verify(cert):
    m, L, R = cert["m"], cert["L"], cert["R"]
    n = L * m
    ld, kd, wd = cert["lambda_den"], cert["kernel_den"], cert["weight_den"]
    assert cert["model"] == "B"
    assert len(cert["lambda"]) == R and all(v >= 0 for v in cert["lambda"])
    assert sum(cert["lambda"]) == ld, "lambda sum"
    for r in range(R):
        assert len(cert["kernels"][r]) == m
        assert all(v >= 0 for v in cert["kernels"][r])
        assert sum(cert["kernels"][r]) == kd, f"kernel {r} sum"
        assert len(cert["weights_L"][r]) == n and len(cert["weights_R"][r]) == n
    D = ld * kd * wd
    min_slack = {}
    for side in ("L", "R"):
        nums = covering_numerators(cert, side)
        slacks = [Fraction(int(v) - D, D) for v in nums]
        min_slack[side] = min(slacks)
        assert min_slack[side] >= 0, f"covering {side} violated: {min_slack[side]}"
    a = Fraction(m * sum(cert["lambda"][r] * sum(v * v for v in cert["kernels"][r])
                         for r in range(R)), ld * kd * kd)
    excess = sum(cert["lambda"][r] * (
        Fraction(sum(v * v for v in cert["weights_L"][r]), wd * wd) - n
        + Fraction(sum(v * v for v in cert["weights_R"][r]), wd * wd) - n)
        for r in range(R))
    b = 1 + excess / (m * ld)
    assert b > 0, "b <= 0"
    ab = a * b
    asym_kernel = any(cert["kernels"][r] != cert["kernels"][r][::-1] for r in range(R))
    asym_weights = cert["weights_L"] != cert["weights_R"]
    return dict(a=a, b=b, ab=ab, gamma=float(ab) ** 0.5,
                ab_minus_8_9=ab - Fraction(8, 9),
                beats_floor=ab < Fraction(8, 9),
                min_slack_L=min_slack["L"], min_slack_R=min_slack["R"],
                asymmetric_kernel=asym_kernel, asymmetric_weights=asym_weights)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        with open(path) as fh:
            cert = json.load(fh)
        res = verify(cert)
        print(f"== {path}")
        print(f"   m={cert['m']} L={cert['L']} R={cert['R']} "
              f"asym_kernel={res['asymmetric_kernel']} asym_weights={res['asymmetric_weights']}")
        print(f"   a = {res['a']} = {float(res['a']):.15f}")
        print(f"   b = {res['b']} = {float(res['b']):.15f}")
        print(f"   ab = {res['ab']}")
        print(f"   ab = {float(res['ab']):.15f}   gamma = {res['gamma']:.15f}")
        print(f"   ab - 8/9 = {res['ab_minus_8_9']} = {float(res['ab_minus_8_9']):+.6e}")
        print(f"   beats floor 2sqrt2/3: {res['beats_floor']}")
        print(f"   min covering slack L={float(res['min_slack_L']):.3e} "
              f"R={float(res['min_slack_R']):.3e} (exact Fractions >= 0 checked)")
