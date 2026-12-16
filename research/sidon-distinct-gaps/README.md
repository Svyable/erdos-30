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


## Literature cross-check and rank demotion (2026-12-12)

**This bound is weaker than classical Singer.** Imre Z. Ruzsa's published 2026 survey *Sidon sets from Erdős and Turán to yesterday* (J. London Math. Soc. 114:e70702, [DOI](https://doi.org/10.1112/jlms.70702), §3) explicitly gets `S(p²) ≥ p+1` from a large cyclic gap in Singer's perfect difference set; indeed Erdős/Chowla already observed this in 1944. Hence the Bose-based 3/4 result **is not a new advance on h(N)**. Retain this draft as general-purpose formal combinatorial infrastructure, not a discovery.

The high-value unresolved implication is *unbounded normalized largest Singer gaps*: if prime-indexed Singer sets (size p+1 modulo p²+p+1) have gaps G_p with G_p/p unbounded along a subsequence, then the integer Sidon surplus h(N)-√N is unbounded. Ruzsa explicitly describes this target as open. The algebra is

`N = p²+p+2−G`, `(p+1)²−N = p+G−1`, hence

`h(N)−√N ≥ (p+1)−√N = (p+G−1)/(p+1+√N) ≥ (p+G−1)/(2(p+1))`.

The new `GapToSurplus.lean` isolates only the last inequality and fixed-C bridge over reals. The missing quantifier-changing result **G_p/p unbounded** is not an assumption secretly inserted into a claimed unconditional theorem; it remains explicitly open. The source also notes computationally exceptional Singer gaps, which are *not* a proof of an infinite growth law.

## Executed finite controls

At the branch's companion checker `replay.py`, both `python3 replay.py` and `python3 -O replay.py` exited 0 on the authorized Mac (2026-12-12). These tests used a primitive generator of quadratic finite fields to build actual modular Bose sets for odd primes 3,5,7,11,13,17,19,23,29; verified modular Sidon, distinct clockwise gaps, the maximum-gap budget, rotation preserving modular and integer Sidon, and exact strict 3/4 margin. Independently exhaustively tested **5,798** positive distinct gap families through M=12, and a non-Sidon modular counterexample. Finite computational evidence only, not a substitute for a universal Lean theorem.


## Falsified converse

The implication *modular Sidon ⇒ distinct clockwise adjacent gaps* cannot be reversed. In the cyclic group Z/10Z, the set {0,1,3,6} has clockwise gaps 1,2,3,4, all distinct, yet is not Sidon: 0+6 = 3+3. This genuine smallest-found finite witness blocks any clone that tries to infer a full difference-injectivity property from the adjacent-gap profile alone. The checker tests both directions separately, and the Lean oriented-edge theorem asserts only the valid forward direction.


## Local Lean certificates (2026-12-12, macOS, v4.35.0-rc2)

- `lake env lean -DwarningAsError=true SidonOrientedEdges.lean`: **exit 0** after replacing an unsupported embedding notation with an explicit injective function. `oriented_difference_unique` and `oriented_edge_injective`: `#print axioms` gives `[propext]` for each.
- `lake env lean -DwarningAsError=true GapToSurplus.lean`: **exit 0**. `singer_gap_surplus_real` and `singer_gap_forces_excess`: `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for each.
- `CyclicGapBudget.lean`: prior compile revealed and fixed two tactic elaboration issues; **latest local strict compile pending** at this documentation revision. Its `#print axioms` from the failed attempt included `sorryAx`; do not claim PURE until it compiles cleanly.

These are local module builds at the toolchain pin, **not** a completed exact-head GitHub Actions job or a proof of the open conjecture. The GitHub Actions job independently recompiles the checked-in modules.
