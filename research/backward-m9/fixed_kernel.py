#!/usr/bin/env python3
"""M9 fixed-kernel scan (R=1): which continuum kernel shape forces gamma -> 2*sqrt(2)/3?

Candidate continuum densities phi on [0,1] (symmetric, integral 1), sampled as
p_i ~ phi((i+1/2)/m)/m and renormalized; boundary weights solved exactly by the
inner QP (paper Sec. 3.1) via fastqp.solve_boundary_fast.

  tent    phi(x) = 4*min(x, 1-x)              (a* = 4/3)
  uniform phi(x) = 1                          (a* = 1)
  onecos  phi(x) = 1 - cos(2*pi*x)            (a* = 3/2)
  parab   phi(x) = 6*x*(1-x)                  (a* = 6/5)
  gauss   phi(x) ~ truncated Gaussian, sd .25 (a* ~ 1.5, peaked)

Run: python3 fixed_kernel.py   (numpy/scipy; reuses in-repo fastqp.py)
"""
import math
import sys
import time
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / "hou-zhao-optimize" / "search"
sys.path.insert(0, str(SEARCH))
from fastqp import solve_boundary_fast  # noqa: E402
from optimize import solve_boundary  # noqa: E402

FLOOR = 2 * math.sqrt(2) / 3


def sample(phi, m):
    x = (np.arange(m) + 0.5) / m
    p = phi(x)
    p = np.maximum(p, 0.0)
    return p / p.sum()


def tent(x):
    return 4 * np.minimum(x, 1 - x)


def uniform(x):
    return np.ones_like(x)


def onecos(x):
    return 1 - np.cos(2 * np.pi * x)


def parab(x):
    return 6 * x * (1 - x)


def gauss(x):
    return np.exp(-((x - 0.5) ** 2) / (2 * 0.25**2))


SHAPES = {"tent": tent, "uniform": uniform, "onecos": onecos,
          "parab": parab, "gauss": gauss}


def main():
    print(f"floor 2*sqrt(2)/3 = {FLOOR:.15f}\n")
    for m in [64, 128, 256]:
        for name, phi in SHAPES.items():
            p = sample(phi, m)
            t0 = time.time()
            gam, a, b = solve_boundary_fast([p], [1.0], 4)
            print(f"m={m:4d} L=4 R=1 {name:8s} a={a:.6f} b={b:.6f} "
                  f"gamma={gam:.10f} gap={gam - FLOOR:.6e} "
                  f"gap*m^2={(gam - FLOOR) * m * m:.4f}  ({time.time() - t0:.1f}s)")
        print()

    # L-sensitivity for the tent at m=128.
    p = sample(tent, 128)
    for L in [2, 3, 4, 6]:
        gam, a, b = solve_boundary_fast([p], [1.0], L)
        print(f"tent m=128 L={L}: gamma={gam:.10f} gap={gam - FLOOR:.6e}")


if __name__ == "__main__":
    main()
