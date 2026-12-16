# Erdős #30 — cyclic Sidon gap bridge (Dec 12, 2026)

**Status:** finite Lean spine; **not** an Erdős #30 resolution, nor a new
asymptotic upper bound. The decisive cyclic-gap-to-interval step and the
external Singer construction are NOT transferred to the `Erdos30.h` target
in this subpackage. See the separate `research/singer-unconditional` sketch,
which is not yet verified and is not submitted by this PR.

## Targets and exact bridge

- Canonical target: `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)`,
  using the genuine `IsSidon` unordered-sum condition **including doubles**.
- `SidonDifference.lean` proves (standard, no new math)
  `IsSidon A ∧ a,b,c,d∈A ∧ a≠b ∧ b-a=d-c → a=c ∧ b=d`
  for any additive commutative group.
- `CyclicGap.lean` proves telescoping and the finite cyclic pigeonhole:
  for strictly increasing `a₀<…<aₖ₋₁<M`, some circular gap exceeds `q`
  if `kq<M`. The endpoint wrap is part of the proof.
- The algebraic arithmetic specialization `(p+1)p<p²+p+1` is unconditional.

## Stronger written bridge (not yet kernel-certified)

A Singer modular Sidon set of size `k=p+1` in
`ZMod M`, `M=p²+p+1`, has *pairwise distinct circular gap lengths*:
if two directed gaps are equal, their nonzero oriented group differences
coincide; the proved `nonzero_diff_unique` lemma forces the ordered pairs
to agree. Every cyclic gap is strictly positive, and they add to `M`.
Writing `G=max gap` gives the exact finite inequality

```
  M = sum gaps ≤ k*G - k*(k-1)/2
  G ≥ floor(3p/2)+1
```

Rotate the modular set to place its longest gap at the right boundary.
The other `k` residues then occupy an interval of length
`M-G+1 ≤ p²-floor(p/2)+1`; modular Sidon uniqueness implies ordinary
integer Sidon uniqueness. Thus a fully transported Singer construction
would imply the **classical lower-bound consequence**

```
  h(p²-floor(p/2)+1) ≥ p+1  for every prime p.
```

In particular the excess above `√N` on these endpoints approaches
`5/4` as prime p→∞. This does **not** improve the upper bound of Erdős
#30 and is not represented as a novelty or a solution. The calculation
on this line is **written**, not a checked declaration.

## Independent Singer source, licensing and provenance

A fully proved Singer construction (not a Singer axiom) is available in
`xinjiegit/sidon-palomar` @ `7a3e0ae77a4c83935bb146577005ef71b738f3b7`,
files `SingerLibrary.lean`, `Singer.lean`. The upstream proof authors
are David B. Hulak, Arthur F. Ramos, and Ruy J. G. B. de Queiroz,
derived from `d0d1/singer-theorem-lean` @
`0c890589afc58e8955a5d7c3a609daff6447da31`.
**GPL-3.0-only:** do not silently vendor into an Apache project.
The GPL code is NOT included in this branch. A pinned external
dependency and a successful exact-toolchain build are required before
claiming the Singer step in this repository.

## Falsifiability and verification

`check.py` exhaustively checks 1,265 modular Sidon sets (m=3..14,
small sizes), validates the gap distinctness and compression, checks
Singer residues p=2 and p=3, and rejects a non-Sidon control.
Both `python3 check.py` and `python3 -O check.py` pass locally.
The finite Lean declarations must be compiled with warnings as errors,
their `#print axioms` checked, and the **exact-head CI** must succeed;
a local mathematical derivation is not a Lean certification.

**Missing bridges:** (1) an indexed formal proof that the cyclic gaps
are pairwise distinct, including the wraparound pair; (2) a lossless
rotational transport from `Finset (ZMod M)` to positive integers
while preserving `IsSidon`; (3) a pinned, license-reviewed Singer
dependency; (4) a truly new *upper-bound* mechanism for the open
`h(N)=√N+Oε(N^ε)` conjecture. No conjectural analytic claim crosses
until these obligations are discharged.
