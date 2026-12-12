"""Model B (two-sided asymmetric Hou-Zhao) numerics, written from scratch.

Pinned model (phase1-framework-pin.md S4 / phase1-symmetrization.md S1):
  m,L,R >= 1, n = L*m, lambda in simplex, p^(r) probability vectors (NO symmetry),
  wL^(r), wR^(r) in R^n extended by 1 for j >= n, ptilde_i = p_{m-1-i}.
  Covering:  sum_r lam_r C_q(p^(r), wL^(r)) >= 1,
             sum_r lam_r C_q(ptilde^(r), wR^(r)) >= 1,   q = 0..n
  a = m * sum_r lam_r ||p^(r)||^2
  b = 1 + (1/m) * sum_r lam_r [ (||wL^(r)||^2 - n) + (||wR^(r)||^2 - n) ]
  gamma = sqrt(a*b), require b > 0.

Inner problem (fixed lam, kernels P): Phi(P) = min sum_r lam_r ||w^(r)||^2
s.t. sum_r lam_r A_r w^(r) >= c, where A_r[q,j] = p^(r)_{j-q} (0<=j-q<m),
c_q = 1 - sum_r lam_r * sum_{i: q+i>=n} p^(r)_i, q=0..n-1 (q=n automatic).
Since c = sum_r lam_r A_r 1, the dual is the NNLS problem
  min_{y>=0} sum_r lam_r ||A_r^T y - 2||^2,   Phi = n - (1/4)*minval,
with primal optimum w^(r) = A_r^T y / 2.
Model B: b* = 1 + (Phi(P) + Phi(Ptilde))/m - 2L.
Symmetric class: p symmetric, one w; b* = 1 + 2*Phi(P)/m - 2L.

Envelope gradients (y = dual optimum for a side):
  dPhi/dlam_r   = ||w^(r)||^2 - sum_q y_q C_q(p^(r), w^(r))   (w extended by 1)
  dPhi/dp^(r)_i = -lam_r * sum_{q=0}^{n-1} y_q wtilde^(r)_{q+i}
"""
import numpy as np
from scipy.optimize import nnls


def build_A(p, n):
    """A[q,j] = p[j-q] if 0 <= j-q < m else 0.  Shape (n, n)."""
    m = len(p)
    A = np.zeros((n, n))
    for i in range(m):
        # entries q, j=q+i for q=0..n-1-i
        idx = np.arange(n - i)
        A[idx, idx + i] = p[i]
    return A


def solve_phi(P, lam):
    """P: (R,m) kernels, lam: (R,). Returns dict with Phi, y, W (R,n), slacks."""
    R, m = P.shape
    # n determined by caller via global? pass through P's companion: use attribute-free
    raise RuntimeError("use solve_phi_n")


def solve_phi_n(P, lam, n):
    R, m = P.shape
    As = [build_A(P[r], n) for r in range(R)]
    # stacked weighted NNLS: min sum_r lam_r ||A_r^T y - 2||^2
    M = np.vstack([np.sqrt(lam[r]) * As[r].T for r in range(R)])
    rhs = np.concatenate([2.0 * np.sqrt(lam[r]) * np.ones(n) for r in range(R)])
    y, rnorm = nnls(M, rhs)
    W = np.array([As[r].T @ y / 2.0 for r in range(R)])
    phi_primal = float(np.sum(lam[:, None] * W**2))
    phi_dual = n - 0.25 * rnorm**2
    # covering slacks sum_r lam_r (A_r w^r) - c
    c = np.ones(n)
    qidx = np.arange(n)
    for r in range(R):
        suff = np.concatenate([np.cumsum(P[r][::-1])[::-1], [0.0]])  # suff[k]=sum_{i>=k}
        k = n - qidx
        tail = np.where((k >= 0) & (k <= m), suff[np.clip(k, 0, m)], 0.0)
        c -= lam[r] * tail
    lhs = sum(lam[r] * (As[r] @ W[r]) for r in range(R))
    slack = lhs - c
    return dict(Phi=phi_primal, Phi_dual=float(phi_dual), y=y, W=W,
                min_slack=float(slack.min()), slack=slack, As=As)


def covering_C(p, w, n):
    """C_q(p,w) for q=0..n-1, w extended by 1 past n."""
    m = len(p)
    wext = np.concatenate([w, np.ones(m)])
    return np.correlate(wext, p, "valid")[:n]


def eval_model(lam, P, L, mode="asym"):
    """Return a, b, gamma, and side solutions. mode asym|sym (sym: P symmetric)."""
    R, m = P.shape
    n = L * m
    left = solve_phi_n(P, lam, n)
    a = m * float(np.sum(lam[:, None] * P**2))
    if mode == "asym":
        right = solve_phi_n(P[:, ::-1].copy(), lam, n)
        b = 1.0 + (left["Phi"] + right["Phi"]) / m - 2 * L
    elif mode == "sym":
        right = left
        b = 1.0 + 2.0 * left["Phi"] / m - 2 * L
    else:
        raise ValueError(mode)
    gamma = np.sqrt(a * b) if b > 0 else float("nan")
    return dict(a=a, b=b, gamma=float(gamma), left=left, right=right, n=n)


def _side_grads(P_side, lam, sol, n):
    """dPhi/dlam (R,), dPhi/dP_side (R,m) for one side."""
    R, m = P_side.shape
    y, W = sol["y"], sol["W"]
    dlam = np.empty(R)
    dP = np.empty((R, m))
    for r in range(R):
        C = covering_C(P_side[r], W[r], n)
        dlam[r] = W[r] @ W[r] - y @ C
        wext = np.concatenate([W[r], np.ones(m)])
        # sum_q y_q wext[q+i], i=0..m-1  (correlation)
        dP[r] = -lam[r] * np.correlate(wext, y, "valid")[:m]
    return dlam, dP


def objective_grad(lam, P, L, mode="asym"):
    """f = a*b and gradients wrt lam, P (unconstrained values; caller chains
    through softmax / symmetrization)."""
    R, m = P.shape
    n = L * m
    ev = eval_model(lam, P, L, mode)
    a, b = ev["a"], ev["b"]
    da_dlam = m * np.sum(P**2, axis=1)
    da_dP = 2 * m * lam[:, None] * P
    dl_l, dP_l = _side_grads(P, lam, ev["left"], n)
    if mode == "asym":
        dl_r, dP_r_rev = _side_grads(P[:, ::-1].copy(), lam, ev["right"], n)
        dP_r = dP_r_rev[:, ::-1]
        db_dlam = (dl_l + dl_r) / m
        db_dP = (dP_l + dP_r) / m
    else:
        db_dlam = 2 * dl_l / m
        db_dP = 2 * dP_l / m
    f = a * b
    grad_lam = b * da_dlam + a * db_dlam
    grad_P = b * da_dP + a * db_dP
    return f, grad_lam, grad_P, ev


# ---- parametrizations -------------------------------------------------------

def softmax(u):
    u = u - u.max()
    e = np.exp(u)
    return e / e.sum()


def pack(lam, P, mode):
    """Logits: lam logits (R, dropped if R=1), then per-r kernel logits.
    sym mode: half logits (m even)."""
    R, m = P.shape
    parts = []
    if R > 1:
        parts.append(np.log(np.maximum(lam, 1e-300)))
    for r in range(R):
        if mode == "sym":
            half = P[r][: m // 2]
            parts.append(np.log(np.maximum(half, 1e-300)))
        else:
            parts.append(np.log(np.maximum(P[r], 1e-300)))
    return np.concatenate(parts)


def unpack(x, R, m, mode):
    pos = 0
    if R > 1:
        lam = softmax(x[pos:pos + R]); pos += R
    else:
        lam = np.ones(1)
    P = np.empty((R, m))
    for r in range(R):
        if mode == "sym":
            h = x[pos:pos + m // 2]; pos += m // 2
            pair = np.minimum(np.arange(m), m - 1 - np.arange(m))
            logits = h[pair]
            P[r] = softmax(logits)
        else:
            P[r] = softmax(x[pos:pos + m]); pos += m
    return lam, P


def fg(x, R, m, L, mode):
    lam, P = unpack(x, R, m, mode)
    f, glam, gP, ev = objective_grad(lam, P, L, mode)
    # soft barrier keeping b away from <=0 (should not trigger near optimum)
    if ev["b"] < 0.05:
        pen = 100.0 * (0.05 - ev["b"]) ** 2
        # db gradients recovered: grad = b*da + a*db -> recompute db pieces
        # (cheap enough: use finite structure via objective_grad pieces)
        f = f + pen
    grads = []
    if R > 1:
        grads.append(lam * (glam - lam @ glam))
    for r in range(R):
        if mode == "sym":
            pair = np.minimum(np.arange(m), m - 1 - np.arange(m))
            gh = np.zeros(m // 2)
            np.add.at(gh, pair, gP[r] * P[r])
            pair_mass = np.zeros(m // 2)
            np.add.at(pair_mass, pair, P[r])
            gh = gh - pair_mass * (gP[r] @ P[r])
            grads.append(gh)
        else:
            grads.append(P[r] * (gP[r] - gP[r] @ P[r]))
    return f, np.concatenate(grads)


def optimize(lam0, P0, L, mode="asym", maxiter=500):
    from scipy.optimize import minimize
    R, m = P0.shape
    x0 = pack(lam0, P0, mode)
    res = minimize(fg, x0, args=(R, m, L, mode), jac=True, method="L-BFGS-B",
                   options=dict(maxiter=maxiter, ftol=1e-18, maxcor=30))
    lam, P = unpack(res.x, R, m, mode)
    ev = eval_model(lam, P, L, mode)
    return dict(lam=lam, P=P, a=ev["a"], b=ev["b"], gamma=ev["gamma"],
                ab=ev["a"] * ev["b"], nit=res.nit, fun=float(res.fun),
                min_slack_L=ev["left"]["min_slack"],
                min_slack_R=ev["right"]["min_slack"],
                phi_gap_L=abs(ev["left"]["Phi"] - ev["left"]["Phi_dual"]),
                phi_gap_R=abs(ev["right"]["Phi"] - ev["right"]["Phi_dual"]),
                W_L=ev["left"]["W"], W_R=ev["right"]["W"], success=bool(res.success),
                message=str(res.message))
