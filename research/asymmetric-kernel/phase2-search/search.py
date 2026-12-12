"""Phase 2A model-B search driver. Stages append JSONL records to
results/runs.jsonl and save best (lam,P,W) per (mode,m,L,R) to results/best_*.npz.
Float search only; exact certification is separate (rationalize.py/verify.py).
"""
import json, os, time
import numpy as np
from model_b import optimize, eval_model

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)
FLOOR = 2 * np.sqrt(2) / 3


def xgrid(m):
    return (np.arange(m) + 0.5) / m


def norm_rows(P):
    P = np.maximum(P, 1e-300)
    return P / P.sum(axis=1, keepdims=True)


def seeds_R1(m, mode, rng):
    x = xgrid(m); t = 2 * x - 1
    if mode == "asym":
        dens = {
            "pow0.5": x**0.5, "pow1": x.copy(), "pow2": x**2,
            "pow0.25": x**0.25, "beta2_0.5": x**2 * (1 - x)**0.5,
            "exp2x": np.exp(2 * x), "exp-2x": np.exp(-2 * x),
        }
        if m <= 16:
            for k in range(3):
                d = rng.dirichlet(np.full(m, 1.5))
                dens[f"rand{k}"] = np.convolve(np.pad(d, 1, mode="edge"),
                                               [0.25, 0.5, 0.25], "valid")
    else:
        dens = {
            "bump1": 0.2 + (1 - t**2), "bump2": 0.05 + (1 - t**2)**2,
            "U4": 0.3 + 3 * t**4, "edge": 0.2 + np.exp(-8 * x) + np.exp(-8 * (1 - x)),
            "cos": 1 + 0.8 * np.cos(np.pi * t)**2,
        }
        if m <= 16:
            for k in range(3):
                d = rng.dirichlet(np.full(m // 2, 1.5))
                dens[f"rand{k}"] = np.concatenate([d, d[::-1]])
    return {k: norm_rows(v[None, :]) for k, v in dens.items()}


def seeds_R(m, R, mode, rng, best_R1=None):
    x = xgrid(m); t = 2 * x - 1
    out = {}
    if mode == "asym":
        alphas = np.linspace(0.15, 2.2, R)
        out["powfam"] = norm_rows(np.array([x**a for a in alphas]))
        out["betafam"] = norm_rows(np.array(
            [x**(0.5 + 0.7 * i) * (1 - x)**(1.5 - 0.35 * i) for i in range(R)]))
    else:
        sigs = np.geomspace(0.15, 3.0, R)
        out["bumpfam"] = norm_rows(np.array(
            [np.exp(-t**2 / (2 * s**2)) + 0.05 for s in sigs]))
        out["mixfam"] = norm_rows(np.array(
            [0.1 + (1 - t**2)**(0.5 + i) if i % 2 == 0 else 0.2 + 3 * t**(2 + 2 * i)
             for i in range(R)]))
    if best_R1 is not None:
        p = best_R1[0]
        noisy = np.array([p * np.exp(0.35 * rng.standard_normal(m))
                          for _ in range(R)])
        if mode == "sym":
            noisy = noisy + noisy[:, ::-1]
        out["repR1noise"] = norm_rows(noisy)
        if mode == "asym" and R >= 2:
            P = np.tile(p, (R, 1)).astype(float)
            P[1] = p[::-1]
            out["reflpair"] = norm_rows(P)
    return out


def upsample(P, m_new):
    """Interpolate kernel densities rho=m*p to a finer grid."""
    R, m = P.shape
    x_old, x_new = xgrid(m), xgrid(m_new)
    rho = np.array([np.interp(x_new, x_old, m * P[r]) for r in range(R)])
    return norm_rows(rho / m_new)


def run_one(mode, m, L, R, seed_label, P0, lam0=None, maxiter=500, tag=""):
    if lam0 is None:
        lam0 = np.ones(R) / R
    t0 = time.time()
    r = optimize(lam0, P0, L, mode, maxiter=maxiter)
    rec = dict(tag=tag, mode=mode, m=m, L=L, R=R, seed=seed_label,
               gamma=r["gamma"], ab=r["ab"], a=r["a"], b=r["b"],
               gamma_minus_floor=r["gamma"] - FLOOR, nit=r["nit"],
               seconds=round(time.time() - t0, 2),
               min_slack=min(r["min_slack_L"], r["min_slack_R"]),
               phi_gap=max(r["phi_gap_L"], r["phi_gap_R"]),
               lam=r["lam"].tolist())
    with open(os.path.join(RES, "runs.jsonl"), "a") as fh:
        fh.write(json.dumps(rec) + "\n")
    # save if best for this (mode,m,L,R)
    path = os.path.join(RES, f"best_{mode}_m{m}_L{L}_R{R}.npz")
    prev = None
    if os.path.exists(path):
        prev = float(np.load(path)["gamma"])
    if prev is None or r["gamma"] < prev:
        np.savez(path, lam=r["lam"], P=r["P"], W_L=r["W_L"], W_R=r["W_R"],
                 gamma=r["gamma"], a=r["a"], b=r["b"], m=m, L=L, R=R,
                 mode=mode, seed=seed_label)
    print(f"{tag} {mode} m={m} L={L} R={R} seed={seed_label} "
          f"gamma={r['gamma']:.9f} gap_floor={r['gamma']-FLOOR:+.3e} "
          f"a={r['a']:.6f} b={r['b']:.6f} nit={r['nit']} {rec['seconds']}s",
          flush=True)
    return r


def load_best(mode, m, L, R):
    path = os.path.join(RES, f"best_{mode}_m{m}_L{L}_R{R}.npz")
    if not os.path.exists(path):
        return None
    d = np.load(path)
    return d["lam"], d["P"], float(d["gamma"])


if __name__ == "__main__":
    import sys
    stage = sys.argv[1]
    rng = np.random.default_rng(20261210)
    if stage == "r1scan":
        combos = [(m, L) for m in (2, 4, 8, 16) for L in (2, 3, 4, 6)]
        combos += [(32, L) for L in (3, 4, 6, 8)] + [(64, L) for L in (4, 6)]
        for m, L in combos:
            for mode in ("asym", "sym"):
                sd = seeds_R1(m, mode, rng)
                if m >= 64:
                    keep = ("pow0.5", "pow1", "pow2") if mode == "asym" \
                        else ("bump1", "bump2", "edge")
                    sd = {k: sd[k] for k in keep}
                    prev = load_best(mode, 32, L if L in (4, 6) else 4, 1)
                    if prev is not None:
                        sd["upsample32"] = upsample(prev[1], m)
                for label, P0 in sd.items():
                    run_one(mode, m, L, 1, label, P0, tag="r1scan")
    elif stage == "rscan":
        for m, L in [(16, 4), (32, 4), (32, 6)]:
            for mode in ("asym", "sym"):
                b1 = load_best(mode, m, L, 1)
                for R in (2, 4, 8):
                    if m == 32 and L == 6 and R == 8:
                        continue  # fg ~1s; R4 suffices at L6, R8 done at L4
                    sd = seeds_R(m, R, mode, rng, b1[1] if b1 else None)
                    if R == 8:
                        sd = {k: sd[k] for k in list(sd)[:2]}
                    for label, P0 in sd.items():
                        run_one(mode, m, L, R, label, P0, tag="rscan")
    elif stage == "bigm":
        # m=64 R in 2,4 and m=128 R in 1,2,4 (L=4), warm-started by upsampling
        for mode in ("asym", "sym"):
            for R in (2, 4):
                prev = load_best(mode, 32, 4, R)
                if prev:
                    run_one(mode, 64, 4, R, "upsample32",
                            upsample(prev[1], 64), prev[0], tag="bigm")
            for R in (1, 2, 4):
                prev = load_best(mode, 64, 4, R) or load_best(mode, 32, 4, R)
                if prev:
                    run_one(mode, 128, 4, R, "upsample",
                            upsample(prev[1], 128), prev[0], tag="bigm")
    elif stage == "bigm2":
        # m=256 asym R1/R2, sym R4 (L=4); plus L=6 check at m=128 asym R2
        for mode, R in [("asym", 1), ("asym", 2), ("sym", 4)]:
            prev = load_best(mode, 128, 4, R)
            if prev:
                run_one(mode, 256, 4, R, "upsample128",
                        upsample(prev[1], 256), prev[0], tag="bigm2")
        prev = load_best("asym", 128, 4, 2)
        if prev:
            run_one("asym", 128, 6, 2, "fromL4", prev[1], prev[0], tag="bigm2")
            run_one("asym", 128, 3, 2, "fromL4", prev[1], prev[0], tag="bigm2")
    print("stage done:", stage)
