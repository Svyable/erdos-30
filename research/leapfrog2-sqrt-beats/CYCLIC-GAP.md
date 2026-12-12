# Leapfrog²: compress Bose–Chowla cyclic gaps

**Target:** Erdős #30, exact Formal Conjectures statement: for all ε>0,
h(N)-√N=O_ε(N^ε). **NOT RESOLVED.**

## Written unconditional corollary — classical construction, not novelty

For every odd prime p, put N_p=p²-(3p-1)/2. Then

    h(N_p) >= p > sqrt(N_p) + 3/4.

This is a classical-type consequence of the *modular* Bose–Chowla construction
(Bose–Chowla: p modular Sidon points in Z/(p²−1)Z). The original Leapfrog²
proof gave only h(p²−1)>=p, whose certified excess tends to zero.

Let m=p²−1 and list the p points around the cyclic group. Let g_i be
the p positive consecutive circular spacings. They are all distinct:
if two oriented edges have the same nonzero residue difference, modular
Sidon uniqueness identifies their ordered endpoints, and hence the edges.
Also ∑g_i=m. If G=max g_i, distinctness forces

    m <= G + (G−1) + ... + (G−p+1)
      = pG − p(p−1)/2.

Thus G >= (3p−1)/2 − 1/p; because p is odd and G integral,
G >= (3p−1)/2.

Cut the circle immediately after the largest gap. Shift the p surviving
residues to integer representatives in {1,...,m−G+1} = {1,...,p²−G}.
Translation and reduction preserve modular Sidon; equality of ordinary
integer sums implies equality modulo m, so the shortened set is an
ordinary integer Sidon set. This gives h(N_p)>=p.

The rational margin identity is exact:

    16 N_p = (4p−3)²−1.

Hence √N_p < p−3/4, proving the strict margin. Infinitely many odd primes
give unbounded N_p and so h(N)−√N >3/4 infinitely often.

### Finite independent checks

`check_cyclic_gap.py` constructs primitive logarithms in GF(p²) for
p=2,3,5,7,11,13,17,19,23,29,31, proves all claimed finite properties
by direct integer equality tests, and shows that mere **integer** Sidon
is insufficient for wrap rotations: {0,1,3} is ordinary Sidon but not
Sidon mod 5, and shift by 4 mod 5 yields the non-Sidon {0,2,4}.
Run in normal and optimized Python, with explicit raises independent of
`assert`.

## Lean pyramid / bridge / clone, with status

* **PURE candidate:** `CyclicGap.exists_empty_translate`, for finite
  additive G, B,I subsets with |B|*|I|<|G|, yields a translate of I
  disjoint from B. The proof is by bounding the forbidden-start image
  of B×I. This file has no sorry/admit/custom axioms; check the exact-head
  GitHub workflow before calling it kernel-certified.
* **Not yet Lean-crossed:** instantiate I={0,...,p−2} in ZMod(p²−1),
  show the cast is injective and rotate the surviving residues to
  [1,p²−p]; bridge the *modular* Sidon predicate to the repository's
  ordinary `IsSidon`.
* **Not yet Lean-crossed:** export a modular Sidon witness from the
  existing finite-field construction `SingerCore.lean`, which presently
  exports only an *integer* Sidon set. Its proof already builds the
  primitive logarithms, so export their congruence-level uniqueness,
  but do not infer it from the integer Sidon statement alone.
* **Not yet Lean-crossed:** prove the p distinct cyclic adjacent gaps
  and finite arithmetic max-sum bound to improve 1/2 to 3/4.
* **Still open in Erdős #30:** the upper error bound
  h(N)≤√N+O_ε(N^ε), and the all-N matching lower error bound.
  The present result is only an infinitely-often lower corollary.

### Existing branch / deduplication

Consolidate in draft PR #64 (Leapfrog²), rather than open a duplicate PR.
The singer-margin theorem there assumes Singer p+1 existence; the Bose
route here aims to avoid that assumption, but does **not** inherit proof
status until the modular construction and integer transfer are certified.
For the published formalization of modular Singer, see Hulak–Ramos–
de Queiroz, arXiv:2605.03274v2; no source was copied.

### Apex-oriented next step

The upper-error wall is fundamentally a *diameter* problem. Let L(k)
denote the minimum diameter of k-point integer Sidon sets. Improving
current bounds from L(k) >= k²−O(k^{3/2}) to

    L(k) >= k²−O_δ(k^{1+δ})   for every δ>0

would yield the **upper half** of the Erdős #30 estimate after inverting
k≈√N. It would not by itself supply the all-N lower half. Keep the
diameter statement and its inversion as a separate Lean bridge, and
do not confuse near-optimal finite lower constructions with a solution
of the exponent barrier.


## Prior art and license audit (updated December 12, 2026)

This is **not a novel bound, nor a first formalization of cyclic-gap cutting**.
Hulak–Ramos–de Queiroz, arXiv:2605.03274v2 (May 12, 2026), formalized
the quantitative distinct-cyclic-gap theorem, cyclic interval transfer,
and Singer construction for prime powers. Public proof artifact:

- https://github.com/d0d1/singer-theorem-lean
- pinned source commit: `4a19ca6167dd160b6d16f762c586cfd22d631c69`
- explicit license: **GPL-3.0-only** (verified at the pinned `LICENSE`).

That source already contains `Erdos30/SidonGap.lean` and
`Erdos30/PrimePowerTransfer.lean`. **Do not vendor or silently port its
source to the differently licensed Svyable repository.** Our `CyclicGap.lean`
is an elementary, independently authored covering argument; both that
argument and the 3/4 Bose consequence are classical-type, nonpriority
results. The already-known Singer consequence `h(p²) ≥ p+1` is stronger
at its own (different) endpoint. These are test vectors for provenance
and Lean interfaces, not breakthroughs on Erdős #30.

The #30 resolution effort must now move to the *uniform* (all-N)
subpolynomial-error frontier. An unconditional theorem requiring an
unproved prime-gap statement is not a resolution; an improvement to the
N^(1/4) coefficient is not an exponent improvement.
