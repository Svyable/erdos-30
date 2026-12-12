# Erdős #241 — Green B₃ bound: combinatorial core

Label: **PURE** (Lean, exit 0, `-DwarningAsError=true`, zero `sorry`,
standard axioms only) for everything in `GreenB3Core.lean`.
No `(7/2)^(1/3)` upper bound is claimed here; that is the residual wall
below.

Target variant: `erdos_241.variants.upper_bound`
(Green 2001, Acta Arith. 100, 365–390, Theorem 17:
`f(N) ≤ ((7/2)^(1/3) + o(1)) N^(1/3)`).

## What is proved

For `A : Finset ℤ` with `IsB3 A` (equal triple sums ⇒ equal summand
multisets; equivalence with the 6-permutation form is
`isB3_iff_isB3Perm`):

| Theorem | Statement |
|---|---|
| `GreenB3.tripleCount_le` | `#{a+b-c=x} ≤ 2(1 + |A|·1_A(x))` — Green's `A∗A∗A(x) ≤ 2(1+|A|A(x))` |
| `GreenB3.green_lemma16` | `#{a+b-c-d=x} ≤ 2|A|(1 + #{a-c=x})` — **Green Lemma 16** |
| `GreenB3.quadCount_eq_sum_tripleCount` | `#{a+b-c-d=x} = Σ_{d∈A} #{a+b-c=x+d}` (fibre identity) |
| `GreenB3.tripleSumCount_le_six` | `#{a+b+c=s} ≤ 6` |
| `GreenB3.card_cube_le` | `A ⊆ [1,N]` B₃ ⇒ `|A|³ ≤ 18N` (trivial bound) |
| `GreenB3.sum_diffCount_sq` | `Σ_x r_{A-A}(x)² = #{a+b=c+d}` |
| `GreenB3.sum_pairSumCount_sq` | `Σ_s r_{A+A}(s)² = #{a+b=c+d}` |
| `GreenB3.isB3_image_natCast` | ℕ-multiset B₃ hypothesis ⇒ `IsB3` of cast image in ℤ |
| `GreenB3.card_image_natCast` | cast image preserves cardinality |

Green's `∗` is the alternating-sign correlation
`(f∗g)(x) = Σ_y f(y)g(y-x)` iterated left-to-right, so `A∗A` counts
differences `a-c`, `A∗A∗A` counts `a+b-c`, `A∗A∗A∗A` counts `a+b-c-d`.
The Lean statements are the exact integer forms; no normalisation is
hidden.

Proof shape (Lemma 16): split `a+b-c=x` solutions into generic
(`c∉{a,b}`: at most 2, since `a+b+c₀=a₀+b₀+c` and B₃ forces
`{a,b}={a₀,b₀}`, `c=c₀`) and degenerate (`c=a` or `c=b`: at most
`2|A|·1_A(x)` by injection into `A×Bool`). Then fibre `a+b-c-d=x`
over `d`.

## Duplicate-check / audit note (CLAIM, not verified here)

`nil-commits/Arithmetica4` (Apache-2.0) **claims**
`sidon_b3_upper_bound_beats_green`:
`∀ ε>0, ∀ᶠ N, ∀ A ⊆ [1,N] (ℕ), (multiset B₃) → |A| ≤ ((699/200)^(1/3)+ε) N^(1/3)`
(statement read via GitHub API from `Challenge.lean` at commit
`7761646c406726d6cff80b04037c7420577545fa`, 2026-12-12; proof not
cloned, built, or independently verified by this piece).
Statement check: its B₃ hypothesis is exactly the ℕ-multiset form
bridged by `isB3_image_natCast`, and its ∀A/∀ε form implies the FC
`f N 3` upper-bound variant (with the stronger constant
`699/200 = 3.495 < 7/2`, in line with White's improvement of Green's
constant). `laughingbear/erdos-241-lean` (Apache-2.0) proves the lower
bound only. This piece is therefore independent audit support: the
exact Lemma-16 core any Green/White-route proof needs, proved from
first principles, plus the statement bridge — not a repeat of a
claimed full upper bound.

## Residual wall (exact)

Everything analytic in Green §4–§6: Theorem 12 low-frequency energy
`E(X) = Σ_{0<‖r‖<X} |f̂(r)|⁴ ≥ (1/7)N⁴(1 - C(v/N + N²/X² + X²u²/(vN)))`
on `ℤ_{2N+v}` (test function `p`, eq. (25), `γ(p) > 1/7`; exact `p`
to be re-pinned from the paper before formalising), interval
smoothing `I={1,…,u}`, Parseval, Lemma 14, parameter choice
(`u,v,X`), and assembly to Theorem 17 / the FC `o(1)` form.
Clone inherits the plan, never the status: none of that is proved here.

## Replay

```sh
python3 -O check_green_b3.py   # exhaustive B3 subsets of [1,8] + controls
lake env lean -DwarningAsError=true research/erdos241-green-b3/GreenB3Core.lean
```

Checker controls: positive (known B₃ sets), falsifier (non-B₃
`[1..5]`, `[1..10]` violate both bounds — the checker can fail),
boundary (empty, singleton, `N=0,1`). Explicit raises, so `-O`
cannot disable them.
