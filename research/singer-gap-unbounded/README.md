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
specialization are **not duplicated** here.

## Reproducibility

Toolchain: `leanprover/lean4:v4.35.0-rc2` with locked Mathlib.
Run from repository root:

```sh
lake exe cache get
lake build Erdos30
lake env lean -DwarningAsError=true research/singer-gap-unbounded/GapAmplification.lean
```

The Lean file contains five `#print axioms` audits and zero
`sorry`, `admit`, `native_decide`, or custom axioms.
Exact-head CI remains the authority for a PR merge. **Do not merge
or claim a certified proof until the checks pass.**

Prior-art / research context:
- https://www.erdosproblems.com/30
- https://arxiv.org/abs/2605.03274
- https://onlinelibrary.wiley.com/doi/10.1112/jlms.70702
