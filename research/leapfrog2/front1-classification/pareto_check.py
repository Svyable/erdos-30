#!/usr/bin/env python3
"""Exact/computational falsification checks for the D/V Pareto frontier.

Boxcar pin: H~N^(3/4), d=N^(1/4)D, v=(N^(1/4)/2)V, b=0,
budget=1-2sqrt2/3, floor=2sqrt2/3, eta=floor-c_N.
Pareto identity (asymptotic): eta = d + (v-budget) + e_N,
e_N = (c^2-3c+1)/(2 N^(1/4)) + O(N^(-1/2)) for bounded c.
Inputs are exact-arithmetic measurements from prior burners (D,V as
Fractions where available); this script only transforms them.
"""
import json, math, os
from fractions import Fraction

SQ2 = math.sqrt(2); BUDGET = 1 - 2*SQ2/3; FLOOR = 2*SQ2/3
OUT = {}

def row(label, N, c, d, v):
    eta = FLOOR - c
    resid = eta - (d + (v - BUDGET))          # should equal e_N
    pred = (c*c - 3*c + 1) / (2 * N**0.25)
    return dict(label=label, N=N, c=c, d=d, v=v, v_excess=v-BUDGET,
                eta=eta, pareto_sum=d+(v-BUDGET), residual=resid,
                residual_pred=pred, resid_minus_pred=resid-pred)

rows = []
# Singer-native / greedy (uniform-slack measure_boxcar.json)
p = os.path.expanduser('~/workspace/inverse-path/uniform-slack/measure_boxcar.json')
for r in json.load(open(p)):
    rows.append(row(r['label'], r['N'], r['cN'], r['N14D'], r['N14V2']))
# Algebraic candidates (falsification candidates.json rows; D,V exact Fractions)
p = os.path.expanduser('~/workspace/inverse-path/d-term/falsification/candidates.json')
cand = json.load(open(p))
for r in cand['rows']:
    rows.append(row(r['label'], r['N'], r['c_N'], r['N14D'], r['N14V2']))
OUT['pareto_rows'] = rows

# Singer orbit p=97: cyclic-lemma finite bound vs exact census minima.
# Bound: d >= w^2 N^(1/4) (H-2s-1)/H^2  (s = max strip endpos, if 2s+1<H)
orb = json.load(open(os.path.expanduser(
    '~/workspace/inverse-path/d-term/falsification/orbit_joint.json')))
N0, H, w = orb['N0'], orb['H'], orb['w']
orbit = []
for alpha, rec in orb['min_N14D_given_maxstrip_alpha'].items():
    if rec['N14D'] is None:
        orbit.append(dict(alpha=float(alpha), min_d=None, cyclic_bound=None))
        continue
    s = max(rec['arg'][2], rec['arg'][3])
    bound = w*w * N0**0.25 * max(H - 2*s - 1, 0) / H**2
    orbit.append(dict(alpha=float(alpha), s=s, min_d=rec['N14D'],
                      cyclic_bound=bound, bound_holds=rec['N14D'] >= bound))
OUT['singer_orbit_p97'] = orbit
OUT['singer_orbit_global'] = dict(
    min_d=orb['global_min_N14D'], arg=orb['global_arg'],
    note='D=0 anti-profile: v=0.905, c=+0.050 (FALSIFICATION.md sec.2); '
         'Pareto: eta=%.6f, d+(v-budget)=%.6f' % (
             FLOOR-0.050, 0.905-BUDGET))

# Singer lag prediction: lambda_S(sigma)=sigma => d -> int_0^1 (1-s)s ds = 1/6 exactly
OUT['singer_lag'] = dict(integral=str(Fraction(1,6)), value=1/6)

# lambda(sigma)=0 numeric check via renewal density series (float; proof is written)
import numpy as np
from math import comb, factorial
def dens(x):
    x = np.asarray(x, float); out = np.zeros_like(x)
    for n in range(1, 40):
        t = np.zeros_like(x)
        for k in range(n+1):
            y = x - k
            t += ((-1)**k) * (comb(n,k)/factorial(n-1)) * np.where(y>0, np.maximum(y,0.0)**(n-1), 0.0)
        out += t
    return out
s = np.arange(0, 15.0001, 0.001); f = 0.5*dens(s/SQ2); f[0] = 0.5
lam = {}
for sig in [0.1,0.25,0.5,0.75,1.0,1.2]:
    fs = np.interp(s+sig, s, f, left=1, right=1)
    I = np.trapz(f*fs-1, s)
    lam[str(sig)] = sig - 2*I - SQ2*float(np.interp(sig, s, f))
OUT['lambda_numeric'] = lam
# autocorrelation identity int h(t)h(t+a) = e^a-2a-2/3, h=g-2 (float check)
t = np.arange(0, 15.0001, 0.001); h = dens(t)-2; h[0] = -1.0  # g(0+)=1
ac = {}
for a in [0.1,0.3,0.5,0.70710678,0.9]:
    ha = np.interp(t+a, t, h, right=0.0)
    ac[str(a)] = dict(numeric=float(np.trapz(h*ha, t)),
                      exact=math.exp(a)-2*a-2/3)
OUT['autocorr_numeric'] = ac

print(json.dumps(OUT, indent=1))
json.dump(OUT, open(os.path.join(os.path.dirname(__file__), 'results.json'), 'w'), indent=1)
