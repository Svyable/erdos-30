#!/usr/bin/env python3
"""M9 run 3 (fast Toeplitz inner solver):
 (A) optimize the mixing law over the centred-boxcar family at m=128, L=4
     (widths 2..128, R=64), analytic lambda-gradient;
 (B) free R=1 histogram optimization at m=32/64/128 (paper Table 1: R=1 m=32
     = 0.9461473014);
 (C) free R=8 optimization at m=256, L=6, warm-started from the upsampled
     Track B m=128 certificate -- extends the gap law by one point.

Run: python3 m9_opt3.py   (numpy/scipy; fast_inner.py + gradqp pack/unpack)
Saves boxcar_lambda_m128.json, r1_m{32,64,128}.json, r8_m256.json.
"""
import json
import math
import sys
import time
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / "hou-zhao-optimize" / "search"
sys.path.insert(0, str(SEARCH))
from gradqp import unpack_free, pack_free  # noqa: E402
from fast_inner import solve_fast, pack_grad, FastInner  # noqa: E402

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


def run_boxcar_lambda(m, L, law0, maxiter):
    ks = list(range(2, m + 1, 2))
    kernels = [boxcar(m, k) for k in ks]
    R = len(ks)
    w0 = np.array([float(k) ** law0 for k in ks])
    lam0 = w0 / w0.sum()
    z0 = np.log(lam0[:-1] / lam0[-1])
    inner = FastInner(kernels, L)
    best = {"gamma": inner.solve(lam0, polish=False)[0]}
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
            print(f"[boxcar-lam] eval {count[0]} gamma={g:.10f} "
                  f"best={best['gamma']:.10f} ({time.time() - t0:.0f}s)", flush=True)
        ssum = float(dlam @ lam)
        return g, lam[:-1] * (dlam[:-1] - ssum)

    res = minimize(fg, z0, jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-10})
    lam = softmax(np.concatenate([res.x, [0.0]]))
    g, a, b, _, _ = inner.solve(lam, polish=True)
    print(f"[boxcar-lam] done: gamma={g:.12f} a={a:.6f} b={b:.6f} "
          f"nit={res.nit} nfev={res.nfev} ({time.time() - t0:.0f}s)", flush=True)
    return ks, kernels, lam, g, a, b


def tent_kernel(m):
    x = (np.arange(m) + 0.5) / m
    p = 4 * np.minimum(x, 1 - x)
    return p / p.sum()


def obj_grad(x, R, m, L):
    kernels, lam = unpack_free(x, R, m)
    g, _, _, _, dlam, dp = solve_fast(kernels, lam, L, polish=False)
    return g, pack_grad(dlam, dp, kernels, lam)


def run_free(R, m, L, x0, maxiter, tag):
    best = {"gamma": obj_grad(x0, R, m, L)[0]}
    count = [0]
    t0 = time.time()

    def fg(x):
        try:
            g, gr = obj_grad(x, R, m, L)
        except ValueError:
            return 5.0, np.zeros_like(x)
        count[0] += 1
        if g < best["gamma"]:
            best["gamma"] = g
            best["x"] = x.copy()
        if count[0] % 50 == 0:
            print(f"[{tag}] eval {count[0]} gamma={g:.10f} "
                  f"best={best['gamma']:.10f} ({time.time() - t0:.0f}s)", flush=True)
        return g, gr

    res = minimize(fg, x0, jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-10})
    kernels, lam = unpack_free(res.x, R, m)
    g, a, b, _, _, _ = solve_fast(kernels, lam, L, polish=True)
    print(f"[{tag}] done: gamma={g:.12f} a={a:.6f} b={b:.6f} "
          f"nit={res.nit} nfev={res.nfev} ({time.time() - t0:.0f}s)", flush=True)
    return res.x, g, a, b, kernels, lam


def main():
    print(f"floor = {FLOOR:.12f}\n--- (A) boxcar lambda-optimization, m=128 ---\n")
    ks, kernels, lam, g, a, b = run_boxcar_lambda(128, 4, 2.0, 250)
    print(f"boxcar m=128 optimal-lambda: gamma={g:.10f} a={a:.6f} b={b:.6f} "
          f"gap={g - FLOOR:.6e} gap*m^2={(g - FLOOR) * 128 * 128:.4f}")
    print("lambda at k=2,8,16,32,64,96,128:",
          [f"{lam[ks.index(k)]:.5f}" for k in (2, 8, 16, 32, 64, 96, 128)])
    print("lambda*k^2:", [f"{lam[ks.index(k)] * k * k:.4f}"
                          for k in (2, 8, 16, 32, 64, 96, 128)])
    avg = sum(l * p for p, l in zip(kernels, lam))
    print("mixture-average phi at x=0,1/8,1/4,3/8,1/2:",
          [round(float(avg[int(f * 128)] * 128), 3) for f in (0, 0.125, 0.25, 0.375, 0.5)])
    json.dump({"m": 128, "gamma": g, "a": a, "b": b, "widths": ks,
               "lambdas": [float(v) for v in lam]},
              open(HERE / "boxcar_lambda_m128.json", "w"))

    print("\n--- (B) free R=1 ---\n")
    x0 = pack_free([tent_kernel(32)], [1.0])
    x1, g1, a1, b1, k1, l1 = run_free(1, 32, 4, x0, 400, "R1-m32")
    p1 = k1[0]
    json.dump({"m": 32, "gamma": g1, "a": a1, "b": b1,
               "kernel": [float(v) for v in p1]}, open(HERE / "r1_m32.json", "w"))
    print(f"R=1 m=32 optimum gamma={g1:.10f} gap={g1 - FLOOR:.6e} "
          f"(paper Table 1: 0.9461473014)")
    print("R=1 m=32 kernel phi at x=0,1/8,1/4,3/8,1/2:",
          [round(float(p1[int(f * 32)] * 32), 3) for f in (0, 0.125, 0.25, 0.375, 0.5)])
    p64 = np.repeat(p1, 2) / 2
    p64 = p64 / p64.sum()
    x2, g2, a2, b2, k2, l2 = run_free(1, 64, 4, pack_free([p64], [1.0]), 400, "R1-m64")
    p2 = k2[0]
    json.dump({"m": 64, "gamma": g2, "a": a2, "b": b2,
               "kernel": [float(v) for v in p2]}, open(HERE / "r1_m64.json", "w"))
    print(f"R=1 m=64 optimum gamma={g2:.10f} gap={g2 - FLOOR:.6e} "
          f"gap*m^2={(g2 - FLOOR) * 64 * 64:.4f}")
    print("R=1 m=64 kernel phi at x=0,1/8,1/4,3/8,1/2:",
          [round(float(p2[int(f * 64)] * 64), 3) for f in (0, 0.125, 0.25, 0.375, 0.5)])
    p128 = np.repeat(p2, 2) / 2
    p128 = p128 / p128.sum()
    x3, g3, a3, b3, k3, l3 = run_free(1, 128, 4, pack_free([p128], [1.0]), 400, "R1-m128")
    p3 = k3[0]
    json.dump({"m": 128, "gamma": g3, "a": a3, "b": b3,
               "kernel": [float(v) for v in p3]}, open(HERE / "r1_m128.json", "w"))
    print(f"R=1 m=128 optimum gamma={g3:.10f} gap={g3 - FLOOR:.6e} "
          f"gap*m^2={(g3 - FLOOR) * 128 * 128:.4f}")
    print("R=1 m=128 kernel phi at x=0,1/8,1/4,3/8,1/2:",
          [round(float(p3[int(f * 128)] * 128), 3) for f in (0, 0.125, 0.25, 0.375, 0.5)])

    print("\n--- (C) free R=8, m=256, warm start from Track B m=128 ---\n")
    cert = json.loads((HERE.parent / "hou-zhao-optimize" / "certs"
                       / "cert_m128_L6_R8.json").read_text())
    m0, ld, kd = cert["m"], cert["lambda_den"], cert["kernel_den"]
    lam0 = np.array(cert["lambda"], dtype=float) / ld
    k256 = []
    for p in cert["kernels"]:
        q = np.repeat(np.array(p, dtype=float) / kd, 2) / 2
        k256.append(q / q.sum())
    x0 = pack_free(k256, lam0)
    print("R=8 m=256 start gamma=",
          f"{obj_grad(x0, 8, 256, 6)[0]:.10f}", flush=True)
    x4, g4, a4, b4, k4, l4 = run_free(8, 256, 6, x0, 60, "R8-m256")
    json.dump({"m": 256, "L": 6, "gamma": g4, "a": a4, "b": b4,
               "lambdas": [float(v) for v in l4],
               "kernels": [[float(v) for v in p] for p in k4]},
              open(HERE / "r8_m256.json", "w"))
    print(f"R=8 m=256 optimum gamma={g4:.10f} gap={g4 - FLOOR:.6e} "
          f"gap*m^2={(g4 - FLOOR) * 256 * 256:.4f}")


if __name__ == "__main__":
    main()
