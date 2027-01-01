# Erdős Problem 30: the size of Sidon sets, in Lean 4

A **Sidon set** is a set of integers whose pairwise sums are all different. Let `h(N)` be the largest size of a Sidon set inside `{1, …, N}`. [Erdős Problem 30](https://www.erdosproblems.com/30) asks whether `h(N) = √N + O(N^ε)` for every `ε > 0`.

**That question is open, and this repository does not settle it.** What you will find here are complete Lean proofs of the classical bounds from both sides, and a research folder on what stands in the way of better ones.

## What is proved

| Result | Lean declaration | Mathematics due to |
| --- | --- | --- |
| `h(N) ≤ √N + N^(1/4) + 1` | [`Erdos30.lindstrom`](Erdos30.lean) | Lindström (1969) |
| `h(N) ≤ √N + O(N^(1/4))` | [`Erdos30.erdos_turan`](Solution.lean) | Erdős and Turán (1941) |
| `h(N) ≥ (1 − ε)√N` for all large `N` | [`Erdos30.erdos_30.variants.singer`](Singer.lean) | Singer (1938), through a Bose–Chowla construction |
| `h(N) ~ √N` | [`Erdos30.erdos_30.variants.isEquivalent_sqrt`](IsEquivalentSqrt.lean) | the two bounds combined |
| `h(N) ≤ √N + 0.99529·N^(1/4) + C` | [`cho_s2`](ChoS2b.lean) | Carter, Hunter and O'Bryant, [§2](https://arxiv.org/abs/2310.20032) |

These are formalizations of known theorems, not new mathematics. The last row is the bound the authors prove by hand. Their stronger computer-assisted coefficient, 0.98183, is not formalized here.

The proofs contain no `sorry` and depend only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). [CI](https://github.com/Svyable/erdos-30/actions/workflows/verify.yml) rebuilds them and audits the axioms on every change to `main` ([December 28, 2026 run](https://github.com/Svyable/erdos-30/actions/runs/52383198285)). `Challenge.lean` contains `sorry` on purpose: it holds the bare statements that `Solution.lean` is compared against, and no proof imports it.

## Check it yourself

With [Lean installed](https://lean-lang.org/install/):

```bash
git clone https://github.com/Svyable/erdos-30
cd erdos-30
lake exe cache get
lake build
lake env lean Singer.lean      # prints the axioms Singer's bound uses
```

The toolchain is pinned to Lean and Mathlib v4.35.0-rc2. `lake build` warns about the intentional `sorry`s in `Challenge.lean`.

## Where things are

- `Erdos30.lean`, `Solution.lean`: the upper bounds.
- `SingerCore.lean`, `Singer.lean`, `IsEquivalentSqrt.lean`: the lower bound and the asymptotic.
- `ChoS2.lean`, `ChoS2b.lean`: the 0.99529 bound.
- `Erdos44*.lean`: related results on extending Sidon sets ([Erdős Problem 44](https://www.erdosproblems.com/44)).
- [`research/`](research/): exploratory work on gaps, repair, collisions and endpoint structure. Each folder states its own scope, and some contain conditional results or failed routes.
- [`research/PACKAGING-NOTES.md`](research/PACKAGING-NOTES.md): earlier provenance and registry notes.

## Credit

- The Lindström proof is adapted from [`aimer-qz/erdos-406-lean4-certified`](https://github.com/aimer-qz/erdos-406-lean4-certified), registered as PALOMAR-2026-11-29-000061.
- The lower bound needs primes in short intervals. That comes from the prime number theorem in [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd), vendored here.
- Definitions and problem statements follow [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures).

Corrections are welcome, especially a mismatch between a Lean statement and its source. Please [open an issue](https://github.com/Svyable/erdos-30/issues/new).
