#!/usr/bin/env python3
"""Inner QP solve + analytic gradient of gamma w.r.t. free variables.

Math (paper Sec. 3.1-3.3 + envelope theorem). With G = sum_r lam_r B_r B_r^T
(B_r the banded kernel matrix, B_r[q,j] = p^(r)_{j-q} for 0<=j-q<m),
c_q = 1 - sum_r lam_r * T_r[min(m, n-q)] (T_r[k] = sum_{i>=k} p^(r)_i),
Phi* = max_{y>=0} c^T y - (1/4) y^T G y, the envelope theorem gives, at the
dual maximizer y* (unique primal minimizer => y* is the relevant one):

  dPhi* = (dc)^T y* - (1/4) y*^T (dG) y*.

With u^(r) = B_r^T y* (a convolution of p^(r) with y*) this yields:
  dPhi*/dlam_s = -sum_q y*_q T_s[count_q] - (1/4)||u^(s)||^2
  dPhi*/dp^(s)_i = -lam_s * suffix_y[n-i] - (lam_s/2) * (u^(s) * y)_i
where suffix_y[t] = sum_{q>=t} y*_q and (u*y)_i = sum_j u_j y_{j-i}
(a cross-correlation, computed by convolution).
Combined with da/dlam_s = m||p^(s)||^2, da/dp^(s)_i = 2 m lam_s p^(s)_i,
db = (2/m) dPhi*, dgamma = (b da + a db)/(2 gamma), and the softmax /
half-mirror chain rules, this gives the exact gradient of gamma w.r.t.
the packed free variables x = [half-logits (R*m/2), lambda-logits (R-1)].
"""
import math
import numpy as np
from scipy.linalg import toeplitz
from scipy.optimize import nnls


def _banded(p, n):
    first_row = np.zeros(n)
    first_row[:len(p)] = p
    first_col = np.zeros(n)
    first_col[0] = p[0]
    return toeplitz(first_col, first_row)


def _polish_dual(G, c, y0, tol=1e-11):
    """Active-set polish of max_{y>=0} c^T y - (1/4) y^T G y (KKT iteration)."""
    n = len(c)
    active = set(np.flatnonzero(y0 > 1e-10).tolist())
    for _ in range(4 * n):
        y = np.zeros(n)
        if active:
            idx = np.array(sorted(active), dtype=int)
            GA = G[np.ix_(idx, idx)]
            rhs = 2.0 * c[idx]
            try:
                sol = np.linalg.solve(GA, rhs)
            except np.linalg.LinAlgError:
                sol = np.linalg.lstsq(GA, rhs, rcond=None)[0]
            neg = idx[sol <= 0]
            if len(neg):
                active.remove(int(neg[np.argmin(sol[sol <= 0])]))
                continue
            y[idx] = sol
        grad = c - 0.5 * (G @ y)  # gradient of the dual objective
        inactive = np.array([i for i in range(n) if i not in active], dtype=int)
        if len(inactive):
            worst = inactive[np.argmax(grad[inactive])]
            if grad[worst] > tol:
                active.add(int(worst))
                continue
        return y
    return y


def solve_with_grad(kernels, lambdas, L):
    """Return (gamma, grad_x) with grad_x w.r.t. packed free variables."""
    kernels = [np.asarray(p, dtype=float) for p in kernels]
    lambdas = np.asarray(lambdas, dtype=float)
    R = len(kernels)
    m = len(kernels[0])
    n = L * m
    h = m // 2

    B_list = [_banded(p, n) for p in kernels]
    counts = np.minimum(m, n - np.arange(n))
    c = np.ones(n)
    tails = []
    for p, lam in zip(kernels, lambdas):
        tail = np.concatenate([np.cumsum(p[::-1])[::-1], [0.0]])
        tails.append(tail)
        c -= lam * tail[counts]
    G = np.zeros((n, n))
    for B_r, lam in zip(B_list, lambdas):
        G += lam * (B_r @ B_r.T)
    try:
        chol = np.linalg.cholesky(G)
    except np.linalg.LinAlgError:
        chol = np.linalg.cholesky(G + 1e-12 * np.eye(n))
    target = np.linalg.solve(chol, c)
    y, _ = nnls(0.5 * chol.T, target, maxiter=100 * n)
    y = _polish_dual(G, c, y)

    phi = float(c @ y - 0.25 * (y @ (G @ y)))
    a = m * sum(lam * float(p @ p) for p, lam in zip(kernels, lambdas))
    b = 1.0 + 2.0 * (phi / m - L)
    gamma = math.sqrt(a * b)

    # ---- gradient pieces ----
    suffix_y = np.concatenate([np.cumsum(y[::-1])[::-1], [0.0]])  # suffix_y[t]=sum_{q>=t} y_q
    dphi_dlam = np.zeros(R)
    dphi_dp = []  # per kernel, length m
    for s in range(R):
        p = kernels[s]
        lam = lambdas[s]
        # u = B_r^T y* has length n (boundary index), NOT m:
        # u_j = sum_i p_i y_{j-i} for j = 0..n-1.
        u = np.convolve(p, y)[:n]
        # sum over q of y_q * T_s[count_q]
        dphi_dlam[s] = -float(np.sum(y * tails[s][counts])) - 0.25 * float(u @ u)
        # cross-correlation s_i = sum_j u_j y_{j-i} = (u * y[::-1])[n-1+i]
        cross = np.convolve(u, y[::-1])[n - 1:n - 1 + m]
        dphi_dp.append(-lam * suffix_y[n - np.arange(m)] - 0.5 * lam * cross)
    da_dlam = np.array([m * float(p @ p) for p in kernels])
    da_dp = [2.0 * m * lam * p for p, lam in zip(kernels, lambdas)]
    # dgamma/dtheta = (b*da + a*db)/(2 gamma), db = (2/m) dphi
    coef_a = b / (2.0 * gamma)
    coef_phi = a / (2.0 * gamma) * (2.0 / m)
    dgamma_dlam = coef_a * da_dlam + coef_phi * dphi_dlam
    dgamma_dp = [coef_a * da_dp[s] + coef_phi * dphi_dp[s] for s in range(R)]

    # ---- chain rule to free variables ----
    grad = np.zeros(R * h + (R - 1))
    for s in range(R):
        # half variable: dgamma/dh_i = dgamma/dp_i + dgamma/dp_{m-1-i}
        dhdp = dgamma_dp[s][:h] + dgamma_dp[s][::-1][:h]
        half = kernels[s][:h]  # = softmax(z)/2, sums to 1/2
        # dh_i/dz_j = h_i (delta_ij - 2 h_j)
        grad[s * h:(s + 1) * h] = half * (dhdp - 2.0 * float(dhdp @ half))
    # lambda = softmax(alpha), alpha_{R-1} = 0
    lam = lambdas
    g_lam = dgamma_dlam
    ssum = float(g_lam @ lam)
    grad[R * h:] = lam[:-1] * (g_lam[:-1] - ssum)
    return gamma, grad, dgamma_dlam, dgamma_dp


def unpack_free(x, R, m):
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
    return kernels, e / e.sum()


def pack_free(kernels, lambdas):
    m = len(kernels[0])
    h = m // 2
    parts = []
    for p in kernels:
        parts.append(np.log(np.maximum(p[:h], 1e-300)))
    lam = np.maximum(np.asarray(lambdas, dtype=float), 1e-300)
    parts.append(np.log(lam[:-1] / lam[-1]))
    return np.concatenate(parts)


def objective_and_grad(x, R, m, L):
    kernels, lam = unpack_free(x, R, m)
    g, gr, _, _ = solve_with_grad(kernels, lam, L)
    return g, gr
