#!/usr/bin/env python3
"""M9 trend replay: exact (Fraction) a, b, gamma for every certified system,
plus the gap-to-floor law gamma(m) - 2*sqrt(2)/3 ~ c/m^2.

Sources (all in-repo, exact rational certificates):
  * HZ baseline: research/hou-zhao-optimize/search/hz_baseline_data.json
    (m=32, L=4, R=8; converted by check_cert.hz_to_canonical)
  * Track B certs: research/hou-zhao-optimize/certs/cert_m{32,48,64,96,128}_*.json
Literature points (quoted from Tao's optimization catalog, constants/5a.html,
unrefereed; used only as cross-checks, flagged as such):
  * Var26 m=1024: a = 349525/262144, gamma = 0.942809491151629
  * Nutz26 m=8192 (n=4096): gamma < 0.942809048611
Run: python3 trend.py   (stdlib only)
"""
import json
import math
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / "hou-zhao-optimize" / "search"
CERTS = HERE.parent / "hou-zhao-optimize" / "certs"
sys.path.insert(0, str(SEARCH))
from check_cert import check, hz_to_canonical  # noqa: E402

FLOOR = 2 * math.sqrt(2) / 3


def exact_ab(cert):
    res = check(cert)
    return res["a"], res["b"], res["gamma_sq"]


def main():
    rows = []
    hz = json.loads((SEARCH / "hz_baseline_data.json").read_text())
    rows.append(("HZ baseline", 32, 4, *exact_ab(hz_to_canonical(hz))))
    for m, L in [(32, 5), (48, 6), (64, 6), (96, 6), (128, 6)]:
        cert = json.loads((CERTS / f"cert_m{m}_L{L}_R8.json").read_text())
        rows.append((f"TrackB m={m}", m, L, *exact_ab(cert)))

    print(f"{'system':14s} {'m':>4s} {'a':>20s} {'b':>20s} "
          f"{'gamma':>18s} {'gap':>12s} {'rho':>10s} {'b-2rho/3':>12s}")
    for name, m, L, a, b, g2 in rows:
        gam = math.sqrt(float(g2))
        rho = math.sqrt(2 * float(b) / float(a))
        print(f"{name:14s} {m:4d} {float(a):20.15f} {float(b):20.15f} "
              f"{gam:18.15f} {gam - FLOOR:12.6e} {rho:10.7f} "
              f"{float(b) - 2 * rho / 3:12.6e}")

    # 1/m^2 law for the gap (Track B points only: same family, same R).
    pts = [(m, math.sqrt(float(g2)) - FLOOR) for _, m, _, _, _, g2 in rows[1:]]
    num = sum((g / m**2) for m, g in pts)
    den = sum((1 / m**2) ** 2 for m, g in pts)
    c = num / den
    print(f"\nGap law fit (Track B, R=8): gamma - floor = c/m^2, c = {c:.6f}")
    for m, g in pts:
        print(f"  m={m:4d}  gap={g:.6e}  c/m^2={c / m**2:.6e}  "
              f"ratio gap/(c/m^2)={g / (c / m**2):.4f}")

    # a(m), b(m) vs 1/m and 1/m^2 (Track B). Row tuple: (name, m, L, a, b, g2).
    for idx, lab, target in [(3, "a", 4 / 3), (4, "b", 2 / 3)]:
        xs = [1 / m for _, m, _, _, _, _ in rows[1:]]
        ys = [float(r[idx]) for r in rows[1:]]
        # least squares ys = target + k/m + k2/m^2
        import numpy as np
        X = np.array([[1 / m, 1 / m**2] for _, m, _, _, _, _ in rows[1:]])
        coef, *_ = np.linalg.lstsq(X, np.array(ys) - target, rcond=None)
        pred = target + X @ coef
        print(f"{lab}(m) = {target} + ({coef[0]:+.4f})/m + ({coef[1]:+.4f})/m^2; "
              f"max resid {max(abs(np.array(ys) - pred)):.2e}")
        print(f"   {lab}(m)-{target} times m: ",
              ", ".join(f"{(y - target) * m:+.4f}" for (_, m, _, _, _, _), y
                        in zip(rows[1:], ys)))
    print("a+b:", ", ".join(f"{float(r[3]) + float(r[4]):.7f} (m={r[1]})"
                            for r in rows[1:]))
    print("2-(a+b) times m:", ", ".join(
        f"{(2 - float(r[3]) - float(r[4])) * r[1]:.4f}" for r in rows[1:]))

    # Literature cross-checks (quoted, unrefereed).
    a1024 = F(349525, 262144)
    g1024 = 0.942809491151629
    b1024 = F(g1024) ** 2 / a1024 if False else g1024**2 / float(a1024)
    print(f"\nVar26 m=1024 (quoted): a={float(a1024):.10f} (4/3-a={4/3-float(a1024):.3e}), "
          f"b={b1024:.10f} (2/3-b={2/3-b1024:.3e}), gap={g1024-FLOOR:.3e}, "
          f"gap*m^2={ (g1024-FLOOR)*1024**2:.4f}")
    g8192 = 0.942809048611
    print(f"Nutz26 m=8192 (quoted): gap<{g8192-FLOOR:.3e}, gap*m^2<{(g8192-FLOOR)*8192**2:.4f}")

    # Gap-cancellation identity check on the m=128 cert (exact Fractions).
    _, _, _, a, b, g2 = rows[-1]
    rho = math.sqrt(2 * float(b) / float(a))
    lhs = float(b) - 2 * rho / 3
    gam = math.sqrt(float(g2))
    print(f"\nm=128 identity: b - 2*rho/3 = {lhs:.16e}")
    print(f"  sqrt(a/b)*(b-2rho/3) = {math.sqrt(float(a)/float(b))*lhs:.16e}")
    print(f"  gamma - 2*sqrt(2)/3 = {gam - FLOOR:.16e}")
    print(f"  difference           = {math.sqrt(float(a)/float(b))*lhs - (gam-FLOOR):.3e}")
    # Brief's quoted E+2C split (PR #38 values, 7 sig figs): variance 2.1709365e-5
    # and covering 6.628301e-6 are the SCALED contributions sqrt(a/b)*E, sqrt(a/b)*2C.
    sc = math.sqrt(float(a) / float(b))
    E = 2.1709365e-5 / sc
    C = 6.628301e-6 / (2 * sc)
    print(f"  quoted split: E={E:.7e}, 2C={2*C:.7e}, E+2C={E+2*C:.7e} "
          f"(vs b-2rho/3 = {lhs:.7e}; rel. diff "
          f"{abs(E+2*C-lhs)/lhs:.2e})")


if __name__ == "__main__":
    main()
