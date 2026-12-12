# Distinct cyclic Sidon gaps: the three-quarter margin

**Status (2026-12-12): written unconditional mathematical derivation; isolated Lean source candidates.** Full Erdős #30 is still OPEN. The compiled theorem and transitive axiom audits must be checked at the **exact branch head** before claiming PURE Lean.

## Mathematical statement

Let (h(N)) be the maximum size of a Sidon subset of ([1,N]). For every odd prime (p),

[
hleft(p^2-rac{3p-1}{2}ight) ge p
quad	ext{and hence}quad
hleft(p^2-rac{3p-1}{2}ight) > sqrt{p^2-rac{3p-1}{2}}+rac34.
]

This implies (limsup_{N	oinfty}(h(N)-sqrt N)ge3/4), **not** any positive (N^{1/4})-normalized limsup or the full (N^arepsilon) conjecture.

## Construction and proof

1. Bose–Chowla provides a modular Sidon set (Asubseteqmathbb Z/(p^2-1)) with (|A|=p). In contrast to the usual integer version, **the modular property must be retained** for rotation.
2. Arrange the (p) distinct residues clockwise, with positive clockwise gap lengths (g_1,ldots,g_p). Their sum is (m=p^2-1). All (g_i) are distinct: equality of two gaps would repeat a nonzero directed difference, forbidden by modular Sidon.
3. If (G=max g_i), the (p) positive distinct numbers (G+1-g_i) have sum at least (p(p+1)/2). Thus
   (2m+p(p+1)le2p(G+1)), yielding (2Gge3p-1) for (pge3).
4. Rotate the cyclic set to place its largest gap across the boundary. Its (p) marks are then contained in an integer interval of length (m-G+1le p^2-(3p-1)/2), and remain Sidon because rotation preserves modular sums.
5. For odd primes,
   (p^2-(3p-1)/2=(p-3/4)^2-1/16), so its square root is strictly smaller than (p-3/4).

Step 3 is a universal finite gap inequality, independent of the finite field. The distinct-gap injection is another universal finite lemma. These are separated into the two Lean files and audited independently.

## Verification controls

- Positive: test actual modular Bose–Chowla sets, rotate across their largest gaps, and verify both modular and ordinary Sidon properties.
- Boundary: (p=2) does not satisfy the (3/4) margin; exclude it in the quantified statement. (p=3) is included.
- Falsifier: (A={0,1,2}subseteqmathbb Z/8) has repeated adjacent gap (1), but is **not** modular Sidon. The Sidon hypothesis is necessary.
- The arithmetic max-gap estimate may be nonsharp for particular Bose–Chowla constructions; no optimality is asserted.
- Anti-duplicate: the current lower-bound PR #64 proves only (sqrt N<h(N)) infinitely often using the *unrotated* construction; its Singer (p+1) margin is conditional. This branch uses the modular difference property to rotate and exploits **distinctness** of the consecutive gaps. Priority among other mathematics literature is not established.

## Exact unproved formalization bridges

- CANDIDATE: `CyclicGapBudget.distinct_gap_budget`, `max_gap_two_mul_ge` (finite arithmetic); `oriented_difference_unique`, `oriented_edge_injective` (additive group combinatorics).
- NOT YET formalized here: lift the existing `SingerCore.lean` discrete-log construction from ordinary to modular Sidon; extract the cyclic successor order and its gap sum; cut at a largest gap; derive the statement about `Erdos30.h`.
- Do not label this an unconditional *Lean* proof of the h(N) corollary until these bridges compile and are audited with no proof escapes.

**Provenance:** Bose–Chowla (classical) as discussed in Nathanson (2022), DOI 10.1016/j.jnt.2021.07.021; underlying `SingerCore.lean` exists in this repository. Distinct-gap bound is an elementary deduction; no novelty claim, no copied external formalization.
