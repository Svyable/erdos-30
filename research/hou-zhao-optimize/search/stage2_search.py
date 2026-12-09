#!/usr/bin/env python3
"""Stage 2: push further — more kernels (R=10, 12) at m=32, then finer grid
m=48, L=6 with R=8 -> 11. All joint L-BFGS-B with analytic gradient.
Starts from the Stage-1 optimum (my own firsthand result).
"""
import json
import numpy as np
from scipy.optimize import minimize
from gradqp import objective_and_grad, unpack_free, pack_free


def load(path):
    d = json.load(open(path))
    return d, [np.array(p) for p in d["kernels"]], np.array(d["lambdas"])


def save(path, R, m, L, kernels, lam, gamma):
    json.dump({"R": R, "m": m, "L": L, "gamma": gamma,
               "lambdas": [float(x) for x in lam],
               "kernels": [[float(x) for x in p] for p in kernels]},
              open(path, "w"), indent=1)
    print("saved", path, "gamma=%.12f" % gamma, flush=True)


def run(R, m, L, x0, maxiter, tag):
    import time
    t0 = time.time()
    best = [objective_and_grad(x0, R, m, L)[0]]
    cnt = [0]

    def fg(x):
        g, gr = objective_and_grad(x, R, m, L)
        cnt[0] += 1
        best[0] = min(best[0], g)
        if cnt[0] % 50 == 0:
            print(f"[{tag}] eval {cnt[0]} gamma={g:.10f} best={best[0]:.10f} "
                  f"({time.time()-t0:.0f}s)", flush=True)
        return g, gr

    res = minimize(fg, x0, jac=True, method="L-BFGS-B",
                   options={"maxiter": maxiter, "ftol": 1e-15, "gtol": 1e-10})
    k, l = unpack_free(res.x, R, m)
    print(f"[{tag}] done gamma={res.fun:.12f} nit={res.nit} nfev={res.nfev} "
          f"success={res.success} ({time.time()-t0:.0f}s)", flush=True)
    return res.x, res.fun, k, l


def upsample(kernels, m_new):
    out = []
    for p in kernels:
        h = len(p) // 2
        half = p[:h]
        x_old = (np.arange(h) + 0.5) / h
        x_new = (np.arange(m_new // 2) + 0.5) / (m_new // 2)
        hn = np.interp(x_new, x_old, half)
        hn = hn / hn.sum() * 0.5
        out.append(np.concatenate([hn, hn[::-1]]))
    return out


def add_kernels(kernels, lam, new_kernels, new_weight=0.02):
    lam = np.array(lam, dtype=float) * (1 - new_weight * len(new_kernels))
    lam = np.concatenate([lam, [new_weight] * len(new_kernels)])
    return kernels + new_kernels, lam / lam.sum()


def avg_kernel(kernels):
    return np.mean(kernels, axis=0)


def noisy(kernel, rng, s=0.15):
    h = len(kernel) // 2
    half = np.maximum(kernel[:h] * np.exp(rng.normal(0, s, h)), 1e-12)
    half = half / half.sum() * 0.5
    return np.concatenate([half, half[::-1]])


if __name__ == "__main__":
    rng = np.random.default_rng(7)
    d1, k1, l1 = load("stage1_m32_L5_R8.json")
    print("stage1 gamma:", d1["gamma"], flush=True)

    # 0. Restart robustness at m=32, L=4, R=8 (perturbed stage-1 optimum)
    d14, k14, l14 = load("stage1_m32_L4_R8.json")
    x = pack_free(k14, l14) + rng.normal(0, 0.3, len(pack_free(k14, l14)))
    x, g, k, l = run(8, 32, 4, x, 400, "m32-L4-R8-restart")
    save("stage2_m32_L4_R8_restart.json", 8, 32, 4, k, l, g)

    # 1. R=10 at m=32, L=4
    k10, l10 = add_kernels(k14, l14,
                           [noisy(avg_kernel(k14), rng),
                            noisy(k14[0], rng, 0.25)])
    x, g, k, l = run(10, 32, 4, pack_free(k10, l10), 500, "m32-L4-R10")
    save("stage2_m32_L4_R10.json", 10, 32, 4, k, l, g)

    # 2. R=12 at m=32, L=4
    k12, l12 = add_kernels(k, l,
                           [noisy(avg_kernel(k), rng),
                            noisy(k[3], rng, 0.25)])
    x, g, k, l = run(12, 32, 4, pack_free(k12, l12), 500, "m32-L4-R12")
    save("stage2_m32_L4_R12.json", 12, 32, 4, k, l, g)

    # 3. m=48, L=6, R=8 (upsampled stage-1 L=5 system)
    k48 = upsample(k1, 48)
    x, g, k, l = run(8, 48, 6, pack_free(k48, l1), 500, "m48-L6-R8")
    save("stage2_m48_L6_R8.json", 8, 48, 6, k, l, g)

    # 4. m=48, L=6, R=11
    k11, l11 = add_kernels(k, l,
                           [noisy(avg_kernel(k), rng),
                            noisy(k[0], rng, 0.25),
                            noisy(k[4], rng, 0.25)])
    x, g, k, l = run(11, 48, 6, pack_free(k11, l11), 600, "m48-L6-R11")
    save("stage2_m48_L6_R11.json", 11, 48, 6, k, l, g)
