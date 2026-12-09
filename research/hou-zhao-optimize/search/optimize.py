#!/usr/bin/env python3
"""Numerical optimizer for Hou-Zhao kernel-boundary systems (my own code).

Math (arXiv:2607.01169v3, Sections 2-3, implemented from the paper):
  Given symmetric probability kernels p^(r) (length m) and mixing weights
  lambda (sum 1), the boundary problem is the strictly convex QP (15):
      Phi* = min_w w^T D w  s.t.  B w >= c
  with D = diag(lambda_1 I_n, ..., lambda_R I_n), n = L*m,
  B the n x (R*n) banded matrix with B[q,(r,j)] = lambda_r * p^(r)_{j-q}
  for 0 <= j-q < m, and c_q = 1 - sum_r lambda_r * sum_{i: q+i>=n} p^(r)_i.
  Then b* = 1 + 2*(Phi*/m - L), a = m * sum_r lambda_r * ||p^(r)||^2,
  gamma = sqrt(a*b*).

  The dual (Lemma 3.1) is max_{y>=0} c^T y - (1/4) y^T G y with G = B D^{-1} B^T;
  by Section 3.3 this is an NNLS problem. We solve the dual with
  scipy.optimize.nnls on the Cholesky factor of G (with a QR/jitter
  fallback), then recover w* = (1/2) D^{-1} B^T y*.

Outer search: kernels parametrized as free symmetric histograms
(softmax over a half-vector, mirrored) or Fourier-mode profiles
(exp of a cosine series, as in Section 3.4); mixing weights by softmax.
Objective = gamma from the inner QP. Derivative-free (Powell) outer loop.
"""
import math
import numpy as np
from scipy.optimize import nnls


def solve_boundary(kernels, lambdas, L):
    """Inner QP. Returns dict(gamma, a, b, w[list of arrays], slack_min)."""
    kernels = [np.asarray(p, dtype=float) for p in kernels]
    lambdas = np.asarray(lambdas, dtype=float)
    R = len(kernels)
    m = len(kernels[0])
    n = L * m
    # Paper's B matrix (n x R*n) and c vector.
    A = np.zeros((n, R * n))
    c = np.ones(n)
    for q in range(n):
        count = min(m, n - q)
        for r, (p, lam) in enumerate(zip(kernels, lambdas)):
            A[q, r * n + q: r * n + q + count] = lam * p[:count]
            c[q] -= lam * p[count:].sum()
    # B_tilde = A D^{-1/2} (concatenate A_r / sqrt(lam_r)); G = B_tilde B_tilde^T
    Bt = np.concatenate(
        [A[:, r * n:(r + 1) * n] / math.sqrt(lam)
         for r, lam in enumerate(lambdas)], axis=1)
    G = Bt @ Bt.T
    # NNLS for the dual: min_{y>=0} || 0.5 chol^T y - chol^{-1} c ||^2
    try:
        chol = np.linalg.cholesky(G)
        target = np.linalg.solve(chol, c)
        nnls_mat = 0.5 * chol.T
    except np.linalg.LinAlgError:
        # Jitter fallback (tiny; final certificates are verified exactly anyway)
        G2 = G + 1e-12 * np.eye(n)
        chol = np.linalg.cholesky(G2)
        target = np.linalg.solve(chol, c)
        nnls_mat = 0.5 * chol.T
    y, _ = nnls(nnls_mat, target, maxiter=100 * n)
    aty = A.T @ y
    blocks, primal = [], 0.0
    for r, lam in enumerate(lambdas):
        w = aty[r * n:(r + 1) * n] / (2.0 * lam)
        blocks.append(w)
        primal += lam * float(w @ w)
    slack = A @ np.concatenate(blocks) - c
    dual = float(c @ y - 0.25 * (y @ (G @ y)))
    a = m * sum(lam * float(p @ p) for p, lam in zip(kernels, lambdas))
    b = 1.0 + 2.0 * (primal / m - L)
    return {"gamma": math.sqrt(a * b), "a": a, "b": b, "w": blocks,
            "slack_min": float(slack.min()), "primal": primal, "dual": dual,
            "gap": abs(primal - dual)}


def symmetric_from_half(half):
    half = np.asarray(half, dtype=float)
    half = 0.5 * half / half.sum()
    return np.concatenate([half, half[::-1]])


def half_softmax(z):
    z = np.asarray(z, dtype=float)
    z = z - z.max()
    e = np.exp(z)
    return 0.5 * e / e.sum()


def kernel_from_half_softmax(z):
    h = half_softmax(z)
    return np.concatenate([h, h[::-1]])


def mode_kernel(theta, m):
    theta = np.asarray(theta, dtype=float)
    x = (np.arange(m) + 0.5) / m - 0.5
    basis = np.column_stack([np.cos(2 * np.pi * (k + 1) * x)
                             for k in range(len(theta))])
    z = basis @ theta
    z -= z.max()
    p = np.exp(z)
    p = 0.5 * (p + p[::-1])
    return p / p.sum()


def softmax(z):
    z = np.asarray(z, dtype=float)
    z = z - z.max()
    e = np.exp(z)
    e = np.maximum(e, 1e-300)
    return e / e.sum()


def gamma_of(kernels, lambdas, L):
    return solve_boundary(kernels, lambdas, L)["gamma"]
