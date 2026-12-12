#!/usr/bin/env python3
"""M9 run 4: boxcar lambda-optimization at m=256, L=4 (widths 2..256, R=128),
extending the gap law by one point. FastInner precomputation + analytic
lambda-gradient. Start law: lambda ~ k^2.
Run: python3 m9_m256.py
Saves boxcar_lambda_m256.json next to this file.
"""
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from fast_inner import FastInner  # noqa: E402

FLOOR = 2 * math.sqrt(2) / 3


def boxcar(m, k):
    p = np.zeros(m)
    lo = (m - k) // 2
    p[lo:lo + k] = 1.0 / k
    return p


def softmax(z):
    z = z - z.max()
    e = np.exp(z)
    return e / e.sum()


def main():
    m, L = 256, 4
    ks = list(range(2, m + 1, 2))
    kernels = [boxcar(m, k) for k in ks]
    R = len(ks)
    w0 = np.array([float(k) ** 2 for k in ks])
    lam0 = w0 / w0.sum()
    z0 = np.log(lam0[:-1] / lam0[-1])
    t0 = time.time()
    inner = FastInner(kernels, L)
    print(f"precompute ({time.time() - t0:.0f}s)", flush=True)
    g0 = inner.solve(lam0, polish=False)[0]
    print(f"start (lam~k^2): gamma={g0:.10f} gap={g0 - FLOOR:.6e}", flush=True)
    best = {"gamma": g0}
    count = [0]
    t0 = time.time()

    def fg(z):
        lam = softmax(np.concatenate([z, [0.0]]))
        try:
            g, _, _, _, dlam = inner.solve(lam, polish=False)
        except ValueError:
            return 5.0, np.zeros_like(z)
        count[0] += 1
        if g < best["gamma"]:
            best["gamma"] = g
            best["lam"] = lam.copy()
        if count[0] % 25 == 0:
            print(f"[boxcar-m256] eval {count[0]} gamma={g:.10f} "
                  f"best={best['gamma']:.10f} ({time.time() - t0:.0f}s)", flush=True)
        ssum = float(dlam @ lam)
        return g, lam[:-1] * (dlam[:-1] - ssum)

    res = minimize(fg, z0, jac=True, method="L-BFGS-B",
                   options={"maxiter": 120, "ftol": 1e-15, "gtol": 1e-10})
    lam = softmax(np.concatenate([res.x, [0.0]]))
    g, a, b, _, _ = inner.solve(lam, polish=True)
    print(f"[boxcar-m256] done: gamma={g:.12f} a={a:.6f} b={b:.6f} "
          f"nit={res.nit} nfev={res.nfev} ({time.time() - t0:.0f}s)", flush=True)
    print(f"boxcar m=256 optimal-lambda: gamma={g:.10f} gap={g - FLOOR:.6e} "
          f"gap*m^2={(g - FLOOR) * m * m:.4f}")
    print("lambda at k=2,16,64,128,192,256:",
          [f"{lam[ks.index(k)]:.5f}" for k in (2, 16, 64, 128, 192, 256)])
    json.dump({"m": m, "L": L, "gamma": g, "a": a, "b": b, "widths": ks,
               "lambdas": [float(v) for v in lam]},
              open(HERE / "boxcar_lambda_m256.json", "w"))


if __name__ == "__main__":
    main()
