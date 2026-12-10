#!/usr/bin/env python3
"""Stage 0/1: reproduce the Hou-Zhao baseline with my own QP solver, then L-lift.

Loads the HZ float kernels/lambdas from the published integer tables and
re-solves the boundary QP at L = 4, 5, 6, 8 (same kernels/lambdas; for L > 4
the boundary vectors are re-optimized, which can only decrease b).
"""
import json
import numpy as np
from optimize import solve_boundary, symmetric_from_half


def load_hz_float():
    hz = json.loads(open("hz_baseline_data.json").read())
    m = hz["m"]
    lam = np.array(hz["LAMBDA_INTS"], dtype=float) / hz["DL"]
    kernels = []
    for r in range(1, 9):
        if r == 2:
            kernels.append(np.ones(m) / m)
        else:
            half = np.array(hz["P_HALF_INTS"][str(r)], dtype=float)
            kernels.append(symmetric_from_half(half))
    return kernels, lam


if __name__ == "__main__":
    kernels, lam = load_hz_float()
    print("lambda:", np.round(lam, 6), "sum:", lam.sum())
    for L in (4, 5, 6, 8):
        res = solve_boundary(kernels, lam, L)
        print(f"L={L}: gamma={res['gamma']:.12f} a={res['a']:.12f} "
              f"b={res['b']:.12f} slack_min={res['slack_min']:.2e} "
              f"gap={res['gap']:.2e}")
