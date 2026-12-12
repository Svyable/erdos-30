#!/usr/bin/env python3
"""Exact controls for normalized box-weight transfer.

These controls concern finite lag sets. They do not assert that a lag set
is realized by a Sidon set or by a near-ceiling profile.
"""
from fractions import Fraction as Q

def require(condition, label):
    if not condition:
        raise AssertionError(label)

def box_weight(H, d):
    return Q(H-d, H*H) if 0 <= d < H else Q(0)

def mass(H, missing):
    return sum((box_weight(H, d) for d in missing), Q(0))

def main():
    checks = 0
    for H in range(1, 25):
        for L in range(H+1):
            missing = range(H-L, H)
            b = mass(H, missing)
            u = mass(2*H, missing)
            require(b == Q(L*(L+1), 2*H*H), ("terminal", H, L))
            require(u == Q(L, 4*H)+b/4, ("double", H, L))
            require(u*u <= b, ("unscaled", H, L))
            for r in (0, 1, 2, 8):
                require((r*u)**2 <= r*(r*b), ("scaled", H, L, r))
            checks += 7
    dropped_factor_failures = []
    for m in range(2, 65):
        H, L = m**3, m**2
        missing = range(H-L, H)
        require(H-L > 0, ("positive lags", m))
        b, u = mass(H, missing), mass(2*H, missing)
        beta, mu = m*b, m*u
        require(beta == Q(m*m+1, 2*m**3), ("beta", m))
        require(mu == Q(1, 4)+beta/4, ("mu", m))
        require(mu >= Q(1, 4), ("positive normalized mass", m))
        require(beta <= Q(1, m), ("decay", m))
        require(mu*mu <= m*beta, ("correct transfer", m))
        if mu*mu > beta:
            dropped_factor_failures.append(m)
        checks += 6
    m = 8
    H, L = m**3, m**2
    beta = m*mass(H, range(H-L, H))
    mu = m*mass(2*H, range(H-L, H))
    require((beta, mu) == (Q(65,1024), Q(1089,4096)), "exact witness")
    require(mu*mu-beta == Q(120961,16777216), "strict falsifier")
    require(8 in dropped_factor_failures, "dropped-scale mutation detected")
    require(mass(512, []) == 0, "empty boundary")
    require(mass(512, [512]) == 0 and mass(1024,[512]) > 0, "tail boundary")
    print(f"{checks+5} exact rational controls passed")
    print(f"m=8: beta={beta}, mu={mu}, mu^2-beta={mu*mu-beta}")
    print(f"dropped-scale mutation rejected for {len(dropped_factor_failures)} of 63 power-family instances")
    print("Scope: lag-weight obstruction; Sidon/profile realization unproved.")

if __name__ == "__main__":
    main()
