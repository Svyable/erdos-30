#!/usr/bin/env python3
"""Fast inner QP solver + joint outer optimization (my own code).

Same math as optimize.solve_boundary (paper Sections 3.1-3.3), but with a
vectorized build of the banded matrix B via scipy.linalg.toeplitz, and a
gamma-only fast path for the outer search.
"""
import math
import numpy as np
from scipy.linalg import toeplitz
from scipy.optimize import nnls


def build_system(kernels, lambdas, L):
    """Return (A_list, c, n, m): A_r = lambda_r * banded(p^(r)); c as in Sec 3.1."""
    kernels = [np.asarray(p, dtype=float) for p in kernels]
    lambdas = np.asarray(lambdas, dtype=float)
    m = len(kernels[0])
    n = L * m
    A_list = []
    for p, lam in zip(kernels, lambdas):
        first_row = np.zeros(n)
        first_row[:m] = p
        first_col = np.zeros(n)
        first_col[0] = p[0]
        A_list.append(lam * toeplitz(first_col, first_row))
    # c_q = 1 - sum_r lambda_r * sum_{i >= min(m, n-q)} p_i
    counts = np.minimum(m, n - np.arange(n))
    c = np.ones(n)
    for p, lam in zip(kernels, lambdas):
        tail = np.concatenate([np.cumsum(p[::-1])[::-1], [0.0]])  # tail[k] = sum_{i>=k} p_i
        c -= lam * tail[counts]
    return A_list, c, n, m


def solve_boundary_fast(kernels, lambdas, L):
    """Return (gamma, a, b). Dual NNLS via Cholesky of G = sum_r A_r A_r^T / lam_r."""
    A_list, c, n, m = build_system(kernels, lambdas, L)
    G = np.zeros((n, n))
    for A_r, lam in zip(A_list, lambdas):
        G += (A_r @ A_r.T) / lam
    try:
        chol = np.linalg.cholesky(G)
    except np.linalg.LinAlgError:
        chol = np.linalg.cholesky(G + 1e-12 * np.eye(n))
    target = np.linalg.solve(chol, c)
    y, _ = nnls(0.5 * chol.T, target, maxiter=100 * n)
    # primal objective Phi* = dual value at optimum: c.y - (1/4) y^T G y
    phi = float(c @ y - 0.25 * (y @ (G @ y)))
    a = m * sum(lam * float(p @ p) for p, lam in zip(kernels, lambdas))
    b = 1.0 + 2.0 * (phi / m - L)
    return math.sqrt(a * b), a, b


def solve_boundary_full(kernels, lambdas, L):
    """Full solve returning gamma, a, b, boundary vectors w, min slack."""
    from optimize import solve_boundary
    return solve_boundary(kernels, lambdas, L)


def unpack_free(x, R, m):
    """x = [half-logits for R kernels (R*m/2), lambda logits (R-1)].
    Returns (kernels, lambdas)."""
    h = m // 2
    kernels = []
    for r in range(R):
        z = x[r * h:(r + 1) * h]
        z = z - z.max()
        e = np.exp(z)
        half = 0.5 * e / e.sum()
        kernels.append(np.concatenate([half, half[::-1]]))
    logits = np.concatenate([x[R * h:], [0.0]])
    logits = logits - logits.max()
    e = np.exp(logits)
    lam = e / e.sum()
    return kernels, lam


def pack_free(kernels, lambdas):
    """Inverse of unpack_free (up to additive constants)."""
    m = len(kernels[0])
    h = m // 2
    parts = []
    for p in kernels:
        half = np.maximum(p[:h], 1e-300)
        parts.append(np.log(half))
    lam = np.maximum(np.asarray(lambdas, dtype=float), 1e-300)
    parts.append(np.log(lam[:-1] / lam[-1]))
    return np.concatenate(parts)
