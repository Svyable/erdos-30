# Erdős #153 — Bendkule certificate audit + Lean core

**Verdict:** CLAIM (written + exact replay), core interface PURE Lean.
Not divergence, not #30 improvement, not submission-ready.

## Claim audited

Bendkule, aiXiv:2612.03871v2 (2026-12-11, AI-assisted, unrefereed):
for `f(n)` = min over `n`-element Sidon sets of mean squared sumset
gap, `liminf f(n) ≥ 78553515076/2804263935 = 28.0121689316… > 28`
(+75% over classical Cauchy–Schwarz 16), via sliding-window L² Sidon
stability + exact rational degree-120 Legendre–Hankel PD certificate
(even/odd blocks `M_even`/`M_odd`, weighted Gershgorin margins
97.07× / 112.57× claimed), plus explicit finite-n near-extremal
inequality complementing Yu (aiXiv:2612.00136).

Sven's independent rebuild (2026-12-11 21:34 CST): both rational
matrix certificates rebuilt and passed, exact fraction checks out.
Reusable move: window-count bound → finite polynomial certificate.
Written reduction + exact matrix replay, not Lean.

## What this pass verified

- Exact constant: `> 28`, margin `34124896/2804263935`,
  bracket `28.0121689 < c < 28.0121690` — Lean `norm_num` + replay.py.
- Certificate *shape*: Hankel moment form = weighted sum of squares
  (Lean, standard axioms); window-count L² (Lean); certificate
  interface `F = c + Q, Q ≥ 0 ⇒ F ≥ c` (Lean, conditional).
- Weighted Gershgorin criterion sanity in exact rationals (replay.py):
  passes diagonally dominant data, correctly does not pass raw Hankel
  moment matrices — the Legendre basis + weights are load-bearing,
  not decoration.

## What remains unformalized / unaudited here

1. The analytic reduction: sliding-window L² stability ⇒ decomposition
   `F = c + Q` with `Q` the degree-120 Hankel form. Written only.
2. The degree-120 matrices themselves: Sven replayed them; this pass
   did not have the matrix data in hand and does not re-claim that
   replay. Next flip: vendor `verify_erdos_153.py` data + reflected
   integer Gershgorin checker in Lean (kernel `decide` on rationals
   is the known Rat-irreducibility trap; integer checker first).
3. Novelty/priority vs Yu and classical 16: not audited.
4. Divergence conjecture for #153: untouched. #30: no coefficient,
   no ε/δ implication.

## Bridge to Sidon #30

Same finite shape as anchored windows (PR #36): location-sensitive
window count priced by a finite polynomial certificate. Bendkule's
certificate is translation-invariant (sumset gaps, no endpoint
anchor) — exactly the class Sven's Joint-2 shortcut kill shows is
blind for #30's middle. So the bridge is the *certificate machinery*
(window count → Hankel/Gershgorin finite check), not the statistic:
clone the checker plan into anchored-window budgets, status earned
per closure. Promotion test: anchored statistic `J(A,S,W)` lower
bound via a finite PSD certificate that beats the naive `|S|·W`
budget at profile-realistic demand — falsifier is the homometric
witness family saturating every such certificate.
