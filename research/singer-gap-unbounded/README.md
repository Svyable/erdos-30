# Erdős #30 — long Singer gap to unbounded excess

**Status:** conditional analytic adapter, not a proof of the open conjecture.
No existence of long gaps is asserted. Main statement in
`GapAmplification.lean` uses the canonical `Erdos30.h` (the maximum
cardinality of a Sidon subset of `[1,N]`).

## Exact finite implication

For integers `p,g ≥ 0`, let `N = p²+p+2-g`. Assume
`g ≤ p²+p+2` (to avoid silently truncating natural subtraction), and
assume `p+1 ≤ h(N)` (the Singer construction **after** cutting).

Then

```
             p + g - 1 ≤ 2(p+1) (h(N) - sqrt(N)).
```

Proof: `(p+1)^2-N = p+g-1`;
`2t(t-s) = (t²-s²)+(t-s)²` for `t=p+1` and `s=sqrt N`;
and `h(N)≥t`. No estimates, no asymptotics.

Thus, if `p≥1` and `g≥2(p+1)(K+1)`, then `h(N)-sqrt N≥K`.
The file also proves the exact quantified implication

```
(∀K, ∃ prime p and gap g with a certified p+1 cut and
      g ≥ 2(p+1)(K+1))
→ (∀K, ∃N, h(N)-sqrt N ≥ K).
```

**Unproved hypothesis:** Singer cyclic projective-plane difference sets
having gaps `g/p→∞` along any sequence of primes, together with the
cyclic-gap-to-integer-Sidon translation in this repository's API.
The latter, standard transfer, has already been formalized in
Hulak–Ramos–de Queiroz (2026), arXiv:2605.03274. No theorem here
pretends to discharge the former.

## A falsifier and scope boundary

For `p=2, g=8`, the natural endpoint `N=0`, so `h(N)=0`.
Dropping the `p+1≤h(N)` construction hypothesis would make the claim
false. The theorem also does **not** prove the full Erdős #30 estimate:
unbounded positive excess is a separate question, while #30 asks for
a uniform two-sided subpolynomial error at *all* large endpoints.

The known quantitative largest-gap theorem and its Singer
specialization are **not duplicated** here. In particular, Vichien
Fugsukjit's November 2026 preprint on **dilated Singer sets** already
studies the same automorphism orbit, proves an earlier conditional
Poisson-moment reduction to unbounded excess, and isolates harder
higher-point correlation obstructions. This PR makes no novelty claim
for using dilations or conditioning on long cyclic gaps.

## Independent exact finite controls (not Lean certification)

`check_dilates.py` deterministically builds GF(p³) for 20 primes
p=2,...,71 with primitive cubic class, constructs the trace-zero Singer
set, verifies every nonzero modular difference appears exactly once,
then scans **every unit dilation** and verifies integer Sidon sums after
a largest-gap cut. All arithmetic is exact integers and explicit
`ensure` guards survive `python3 -O`.

- p=43: unoptimized max gap 114 < 3p=129, falsifying an attractive
  fixed-generator universal lower bound; optimized gap = 297.
- p=71: maximizing multiplier u=751 gives largest cyclic gap 635,
  hence 72 integers in [1,4479] with unique unordered pair sums.
  Thus `h(4479) >= 72`, and `h(4479)-sqrt(4479)>5` follows from
  67²=4489>4479. This is **computationally replayed**, not yet
  a kernel-checked finite Lean instance.
- For each tested p, the optimized gap exceeds the seed gap (except p=2).
  This finite observation is NOT asymptotic evidence sufficient for
  a universal gap/p theorem. Non-unit dilation u=0 is a falsifier to
  omitting the invertibility requirement.

Reproduce: `python3 research/singer-gap-unbounded/check_dilates.py` and
`python3 -O research/singer-gap-unbounded/check_dilates.py`.

## A strictly finite alternative to a global Poisson limit

The separate `FiniteBonferroni.lean` module targets the *next*
combinatorial bridge. For a finite family `S` of affine parameters,
let `X(s)` count Singer marks in a chosen window and fix integer `r`.
The classical odd Bonferroni inequality gives

```
0 < ∑ (s∈S) ∑ (j=0)^(2r+1) (-1)^j choose(X(s), j)
  ⇒ ∃s∈S, X(s)=0.
```

This avoids requiring every factorial moment to converge to a Poisson
law, as in the November 2026 conditional literature. For each desired
window length it is enough to prove **one finite signed moment sum**
positive, not a complete limiting distribution. At r=0, the test is
simply `∑(1-X)>0`, i.e. average occupancy less than one: it recovers
ordinary pigeonhole. At higher r the same certificate can exploit
higher correlations. The converse is false: one zero and one two-point
window give `1 + (1-2) = 0` at r=0, despite the empty window.
Nevertheless signed-moment positivity is *still missing* for arbitrarily
large window constants; this is not an unconditional large-gap proof. The finite inclusion-
exclusion machinery is classical mathematics, not a new assertion.

## Reproducibility

Toolchain: `leanprover/lean4:v4.35.0-rc2` with locked Mathlib.
Run from repository root:

```sh
lake exe cache get
lake build Erdos30
lake env lean -DwarningAsError=true research/singer-gap-unbounded/GapAmplification.lean
lake env lean -DwarningAsError=true research/singer-gap-unbounded/FiniteBonferroni.lean
```

The two Lean files contain seven `#print axioms` audits and zero
`sorry`, `admit`, `native_decide`, or custom axioms.
Exact-head CI remains the authority for a PR merge. **Do not merge
or claim a certified proof until the checks pass.**

Prior-art / research context:
- https://www.erdosproblems.com/30
- https://arxiv.org/abs/2605.03274
- https://aixiv.online/abs/2611.00535 (Vichien Fugsukjit, 2026-11)
- https://onlinelibrary.wiley.com/doi/10.1112/jlms.70702
