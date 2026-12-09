#!/usr/bin/env python3
"""Stage 1: joint optimization of all kernels + mixing weights (L-BFGS-B,
analytic gradient) at m=32, L=4, R=8, starting from the Hou-Zhao system.
Then continue at L=5 from the Stage-1 optimum. Saves results as JSON.
"""
import json
import sys
import time
import numpy as np
from scipy.optimize import minimize
from gradqp import objective_and_grad, unpack_free, pack_free
from stage0_baseline import load_hz_float


def run(R, m, L, x0, maxiter, tag):
    best = {"gamma": objective_and_grad(x0, R, m, L)[0]}
    count = [0]
    t0 = time.time()

    def fg(x):
        g, gr = objective_and_grad(x, R, m, L)
        count[0] += 1
        if g < best["gamma"]:
            best["gamma"] = g
            best["x"] = x.copy()
        if count[0] % 25 == 0:
            print(f"[{tag}] eval {count[0]} gamma={g:.10f} "
                  f"best={best['gamma']:.10f} ({time.time()-t0:.0f}s)", flush=True)
        return g, gr

    res = minimize(fg, x0, jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-10})
    kernels, lam = unpack_free(res.x, R, m)
    print(f"[{tag}] done: gamma={res.fun:.12f} nit={res.nit} "
          f"nfev={res.nfev} success={res.success} ({time.time()-t0:.0f}s)", flush=True)
    return res.x, res.fun, kernels, lam


def save(path, R, m, L, kernels, lam, gamma):
    data = {"R": R, "m": m, "L": L, "gamma": gamma,
            "lambdas": [float(x) for x in lam],
            "kernels": [[float(x) for x in p] for p in kernels]}
    json.dump(data, open(path, "w"), indent=1)
    print("saved", path)


if __name__ == "__main__":
    kernels0, lam0 = load_hz_float()
    x0 = pack_free(kernels0, lam0)
    print("start gamma:",
          objective_and_grad(x0, 8, 32, 4)[0], flush=True)
    x1, g1, k1, l1 = run(8, 32, 4, x0, maxiter=400, tag="m32-L4-R8")
    save("stage1_m32_L4_R8.json", 8, 32, 4, k1, l1, g1)
    x2, g2, k2, l2 = run(8, 32, 5, x1, maxiter=400, tag="m32-L5-R8")
    save("stage1_m32_L5_R8.json", 8, 32, 5, k2, l2, g2)
