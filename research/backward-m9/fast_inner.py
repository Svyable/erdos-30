#!/usr/bin/env python3
"""Fast inner QP via the Toeplitz structure (M9).

For kernels p^(r), the banded matrix B_r is Toeplitz, so
G = sum_r lam_r B_r B_r^T is Toeplitz with first row
  g[d] = sum_r lam_r * R_r[d],  R_r[d] = sum_i p^(r)_i p^(r)_{i+d}
(the autocorrelation of p^(r) at lag d; R_r[d] = 0 for |d| >= m).
This replaces the O(R n^3) dense build in fastqp/gradqp by O(R m^2) + one
O(n^3) Cholesky. The dual NNLS, the active-set polish and the envelope-
theorem lambda-gradient are the same math as gradqp.py (paper Sec. 3.1-3.3):
  dPhi*/dlam_s = -sum_q y*_q T_s[count_q] - (1/4)||u^(s)||^2,
  u^(s) = B_s^T y* (convolution of p^(s) with y*),
  dgamma/dlam_s = (b * m||p^(s)||^2 + (2a/m) * dPhi*/dlam_s) / (2 gamma).

Verified below against fastqp.solve_boundary_fast / gradqp.solve_with_grad.
"""
import math
import sys
from pathlib import Path

import numpy as np
from scipy.linalg import toeplitz
from scipy.optimize import nnls

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / "hou-zhao-optimize" / "search"
sys.path.insert(0, str(SEARCH))
from gradqp import _polish_dual  # noqa: E402


def _autocorr(p):
    m = len(p)
    return np.correlate(p, p, mode="full")[m - 1:]  # lags 0..m-1


def _missing_rows(p, n, m):
    """Corner-row missing matrix for one kernel: M[q, q'] for q > n-m,
    as a (m-1) x n array (rows q = n-m+1 .. n-1). M[q,q'] is the part of the
    Toeplitz autocorrelation sum that the truncated band of B omits."""
    M = np.zeros((m - 1, n))
    for qi, q in enumerate(range(n - m + 1, n)):
        imax = n - 1 - q
        lo = max(0, q - m + 1)
        hi = min(n - 1, q + m - 1)
        tt = q - np.arange(lo, hi + 1)
        phi = np.zeros(m)
        phi[imax + 1:] = p[imax + 1:]
        corr = np.correlate(phi, p, mode="full")
        M[qi, lo:hi + 1] = corr[m - 1 - tt]
    return M


class FastInner:
    """Inner QP with per-kernel precomputation (kernels fixed, lambda varies).

    Precomputes autocorrelations, tails and corner missing blocks once;
    each solve is then a tensordot + Cholesky + NNLS. Identical math to
    solve_fast / gradqp.solve_with_grad.
    """

    def __init__(self, kernels, L):
        self.kernels = [np.asarray(p, dtype=float) for p in kernels]
        self.L = L
        self.R = len(kernels)
        self.m = len(kernels[0])
        self.n = L * self.m
        m, n = self.m, self.n
        self.g0 = np.zeros((self.R, n))  # g0[r, :m] = autocorr of kernel r
        self.tails = []
        self.M = np.zeros((self.R, m - 1, n))
        for r, p in enumerate(self.kernels):
            self.g0[r, :m] = _autocorr(p)
            self.tails.append(np.concatenate([np.cumsum(p[::-1])[::-1], [0.0]]))
            self.M[r] = _missing_rows(p, n, m)
        self.counts = np.minimum(m, n - np.arange(n))

    def solve(self, lambdas, polish=False):
        lambdas = np.asarray(lambdas, dtype=float)
        m, n, R = self.m, self.n, self.R
        g = np.tensordot(lambdas, self.g0, axes=1)
        G = toeplitz(g)
        M = np.tensordot(lambdas, self.M, axes=1)  # (m-1) x n
        G[n - m + 1:, :] -= M
        G[:, n - m + 1:] = G[n - m + 1:, :].T
        c = np.ones(n)
        for tail, lam in zip(self.tails, lambdas):
            c -= lam * tail[self.counts]
        try:
            chol = np.linalg.cholesky(G)
        except np.linalg.LinAlgError:
            chol = np.linalg.cholesky(G + 1e-12 * np.eye(n))
        target = np.linalg.solve(chol, c)
        y, _ = nnls(0.5 * chol.T, target, maxiter=100 * n)
        if polish:
            y = _polish_dual(G, c, y)
        phi = float(c @ y - 0.25 * (y @ (G @ y)))
        a = m * sum(lam * float(p @ p) for p, lam in zip(self.kernels, lambdas))
        b = 1.0 + 2.0 * (phi / m - self.L)
        if b <= 0 or a <= 0:
            raise ValueError(f"nonpositive b={b} a={a}")
        gamma = math.sqrt(a * b)
        dphi_dlam = np.zeros(R)
        suffix_y = np.concatenate([np.cumsum(y[::-1])[::-1], [0.0]])
        for s in range(R):
            u = np.convolve(self.kernels[s], y)[:n]
            dphi_dlam[s] = -float(np.sum(y * self.tails[s][self.counts])) \
                - 0.25 * float(u @ u)
        da_dlam = np.array([m * float(p @ p) for p in self.kernels])
        dgamma_dlam = (b * da_dlam + (2.0 * a / m) * dphi_dlam) / (2.0 * gamma)
        return gamma, a, b, y, dgamma_dlam


def solve_fast(kernels, lambdas, L, polish=True):
    """Return (gamma, a, b, y, dgamma_dlam, dgamma_dp). Raises ValueError if b <= 0."""
    kernels = [np.asarray(p, dtype=float) for p in kernels]
    lambdas = np.asarray(lambdas, dtype=float)
    R = len(kernels)
    m = len(kernels[0])
    n = L * m
    g = np.zeros(n)
    tails = []
    for p, lam in zip(kernels, lambdas):
        Rr = _autocorr(p)
        g[:m] += lam * Rr
        tails.append(np.concatenate([np.cumsum(p[::-1])[::-1], [0.0]]))
    G = toeplitz(g)
    # Fix the truncated bottom-right corner (rows q > n-m): the band runs
    # off the edge of B there, so those rows are not given by the full
    # autocorrelation. Row q of B B^T equals the Toeplitz row minus the
    # terms with i > imax = n-1-q; those missing terms are one cross-
    # correlation per (q, kernel), nonzero only in a band |q-q'| < m.
    for q in range(n - m + 1, n):
        imax = n - 1 - q
        lo = max(0, q - m + 1)
        hi = min(n - 1, q + m - 1)
        # t = q - q' runs over [q-hi, q-lo]. corr[m-1-t] = sum_i phi[i] p[i+t].
        tt = q - np.arange(lo, hi + 1)
        row = np.zeros(hi - lo + 1)
        for p, lam in zip(kernels, lambdas):
            phi = np.zeros(m)
            phi[imax + 1:] = p[imax + 1:]
            corr = np.correlate(phi, p, mode="full")
            # missing[q'] = sum_i phi[i] p[i+t] = corr[m-1-t]
            row += lam * corr[m - 1 - tt]
        G[q, lo:hi + 1] -= row
    # Symmetrize: the missing matrix is symmetric, so copy each fixed
    # corner row into its column (this also fixes non-corner rows' entries
    # in corner columns, which no row loop touches).
    for q in range(n - m + 1, n):
        G[:, q] = G[q, :]
    counts = np.minimum(m, n - np.arange(n))
    c = np.ones(n)
    for tail, lam in zip(tails, lambdas):
        c -= lam * tail[counts]
    try:
        chol = np.linalg.cholesky(G)
    except np.linalg.LinAlgError:
        chol = np.linalg.cholesky(G + 1e-12 * np.eye(n))
    target = np.linalg.solve(chol, c)
    y, _ = nnls(0.5 * chol.T, target, maxiter=100 * n)
    if polish:
        y = _polish_dual(G, c, y)
    phi = float(c @ y - 0.25 * (y @ (G @ y)))
    a = m * sum(lam * float(p @ p) for p, lam in zip(kernels, lambdas))
    b = 1.0 + 2.0 * (phi / m - L)
    if b <= 0 or a <= 0:
        raise ValueError(f"nonpositive b={b} a={a}")
    gamma = math.sqrt(a * b)
    dphi_dlam = np.zeros(R)
    dphi_dp = []
    suffix_y = np.concatenate([np.cumsum(y[::-1])[::-1], [0.0]])
    for s in range(R):
        u = np.convolve(kernels[s], y)[:n]
        dphi_dlam[s] = -float(np.sum(y * tails[s][counts])) - 0.25 * float(u @ u)
        cross = np.convolve(u, y[::-1])[n - 1:n - 1 + m]
        dphi_dp.append(-lambdas[s] * suffix_y[n - np.arange(m)]
                       - 0.5 * lambdas[s] * cross)
    da_dlam = np.array([m * float(p @ p) for p in kernels])
    dgamma_dlam = (b * da_dlam + (2.0 * a / m) * dphi_dlam) / (2.0 * gamma)
    coef_a = b / (2.0 * gamma)
    coef_phi = a / (2.0 * gamma) * (2.0 / m)
    dgamma_dp = []
    for s in range(R):
        da_dp = 2.0 * m * lambdas[s] * kernels[s]
        dgamma_dp.append(coef_a * da_dp + coef_phi * dphi_dp[s])
    return gamma, a, b, y, dgamma_dlam, dgamma_dp


def pack_grad(dgamma_dlam, dgamma_dp, kernels, lambdas):
    """Chain rule to the packed free variables
    x = [half-logits (R*m/2), lambda-logits (R-1)] (gradqp convention)."""
    R = len(kernels)
    m = len(kernels[0])
    h = m // 2
    grad = np.zeros(R * h + (R - 1))
    for s in range(R):
        dhdp = dgamma_dp[s][:h] + dgamma_dp[s][::-1][:h]
        half = kernels[s][:h]
        grad[s * h:(s + 1) * h] = half * (dhdp - 2.0 * float(dhdp @ half))
    ssum = float(dgamma_dlam @ lambdas)
    grad[R * h:] = lambdas[:-1] * (dgamma_dlam[:-1] - ssum)
    return grad


if __name__ == "__main__":
    # Verification against the in-repo solvers.
    from fastqp import solve_boundary_fast
    from gradqp import solve_with_grad

    rng = np.random.default_rng(0)
    for (R, m, L) in [(1, 64, 4), (8, 32, 4)]:
        kernels = []
        for _ in range(R):
            half = rng.random(m // 2) + 0.1
            half = 0.5 * half / half.sum()
            kernels.append(np.concatenate([half, half[::-1]]))
        lam = np.ones(R) / R
        g1, a1, b1 = solve_boundary_fast(kernels, lam, L)
        g2, a2, b2, y2, dl2, _dp2 = solve_fast(kernels, lam, L)
        g3, gr3, dl3, _ = solve_with_grad(kernels, lam, L)
        print(f"R={R} m={m}: fastqp gamma={g1:.12f} | toeplitz gamma={g2:.12f} "
              f"| gradqp gamma={g3:.12f}")
        print(f"   a: {a1:.10f} vs {a2:.10f}; b: {b1:.10f} vs {b2:.10f}; "
              f"max|dlam diff| vs gradqp: {np.max(np.abs(dl2 - dl3)):.3e}")
