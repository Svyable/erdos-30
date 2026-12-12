"""Rationalize a float optimum (results/best_*.npz) into an exact model-B
certificate, then verify it exactly with verify.py logic.

Steps: largest-remainder rounding of lambda (den 10^10) and kernels
(den 10^12; symmetric mode rounds the half-vector and mirrors, preserving
exact symmetry); recompute float-optimal boundary vectors for the rounded
(lambda, P) via the NNLS inner QP; round weights UP to den 10^12; compute
exact covering deficits in integer arithmetic and add the minimal uniform
integer bump delta (same delta to every weight entry, both sides) that
repairs all deficits: covering numerator at q grows by delta * S_q with
S_q = sum_r LAM_r * sum_{i: q+i<n} P_i^(r) (reflected P on the right).
delta is reported; it is expected to be a handful of 10^-12 units.
Usage: python3 rationalize.py best_asym_m32_L4_R4.npz certs/name.json
"""
import json, os, sys
import numpy as np
from model_b import solve_phi_n
from verify import covering_numerators, verify

LAM_DEN = 10**10
KER_DEN = 10**12
W_DEN = 10**12


def largest_remainder(v, den):
    raw = np.asarray(v, dtype=float) * den
    base = np.floor(raw).astype(object)
    rem = int(den - sum(int(b) for b in base))
    order = np.argsort(-(raw - np.floor(raw)))
    out = [int(b) for b in base]
    for i in order[:rem]:
        out[i] += 1
    assert sum(out) == den and all(x >= 0 for x in out)
    return out


def rationalize(npz_path):
    d = np.load(npz_path)
    lam, P = d["lam"], d["P"]
    m, L, R = int(d["m"]), int(d["L"]), int(d["R"])
    mode = str(d["mode"])
    n = L * m
    LAM = largest_remainder(lam, LAM_DEN)
    kernels = []
    for r in range(R):
        if mode == "sym":
            half = largest_remainder(P[r][: m // 2] / P[r][: m // 2].sum(),
                                     KER_DEN // 2)
            kernels.append(half + half[::-1])
        else:
            kernels.append(largest_remainder(P[r], KER_DEN))
    lam_f = np.array(LAM) / LAM_DEN
    P_f = np.array(kernels, dtype=float) / KER_DEN
    W = {}
    for side, PP in (("L", P_f), ("R", P_f[:, ::-1].copy())):
        sol = solve_phi_n(PP, lam_f, n)
        W[side] = np.ceil(sol["W"] * W_DEN).astype(object)
    cert = dict(model="B", m=m, L=L, R=R, lambda_den=LAM_DEN, **{"lambda": LAM},
                kernel_den=KER_DEN, kernels=kernels, weight_den=W_DEN,
                weights_L=[[int(v) for v in W["L"][r]] for r in range(R)],
                weights_R=[[int(v) for v in W["R"][r]] for r in range(R)],
                source=os.path.basename(npz_path), float_gamma=float(d["gamma"]))
    # exact deficit repair by uniform bump
    D = LAM_DEN * KER_DEN * W_DEN
    delta = 0
    for side in ("L", "R"):
        nums = covering_numerators(cert, side)
        for q in range(n + 1):
            deficit = D - int(nums[q])
            if deficit > 0:
                S = 0
                for r in range(R):
                    Prow = kernels[r][::-1] if side == "R" else kernels[r]
                    S += LAM[r] * sum(Prow[i] for i in range(m) if q + i < n)
                assert S > 0, f"unrepairable deficit side {side} q={q}"
                delta = max(delta, -(-deficit // S))
    if delta:
        for key in ("weights_L", "weights_R"):
            cert[key] = [[v + delta for v in row] for row in cert[key]]
    cert["repair_delta_units"] = int(delta)
    res = verify(cert)
    return cert, res


if __name__ == "__main__":
    cert, res = rationalize(sys.argv[1])
    with open(sys.argv[2], "w") as fh:
        json.dump(cert, fh)
    print(f"wrote {sys.argv[2]}  repair_delta={cert['repair_delta_units']} units of 1e-12")
    print(f"float gamma={cert['float_gamma']:.15f}  exact gamma={res['gamma']:.15f}  "
          f"ab={float(res['ab']):.15f}  ab-8/9={float(res['ab_minus_8_9']):+.6e}  "
          f"beats_floor={res['beats_floor']}")
