# Renewal deficit port: target 0.94

**Status:** actual-set conditional improvement, not a new universal record.
The missing-distance premise is open uniformly. No claim of mathematical priority.
No changes to the canonical project toolchain or the original donor theorems.

## Pinned donor

Umaru's Lean renewal-kernel proof:
[hhmm-umr/finite-sidon-upper-bound at d0fed5e](https://github.com/hhmm-umr/finite-sidon-upper-bound/tree/d0fed5eb17a0426516170aabfd993b93ab1614cd)
(Lean 4.36.0, Apache-2.0). Its bound for \(N\ge10^7\) is
\[
h(N)\le\sqrt N+\frac{2\sqrt2}{3}N^{1/4}+\frac49 .
\]

The method of retaining missing-distance contributions has substantial prior
art, including O'Bryant, Carter--Hunter--O'Bryant, and Fang's December 2026
work (see https://hexagonmath.org/pdf/2612.01079, Section 2.3).
Here we formalize the *actual* renewal-kernel version, using the pinned donor
rather than treating its analytic conclusions as new hypotheses.

## Exact bridge and budget

For an actual Sidon set \(A\subseteq[1,N]\), set \(k=|A|\),
\(q=N^{1/4}\), \(M=\lfloor\sqrt2 N^{3/4}\rfloor\),
\(T=N-1+M\), \(R=T/M\).
Let \(P=\langle w,w\rangle_\nu\), \(Q=\langle S,S\rangle_\nu\)
be the donor's two norms; \(K=kM\). Let
\[
B=M^2+\frac43(k-1)M+\frac13,\qquad
W=N-1+\frac23 M+205T\,2^{-R}.
\]
The donor kernel is \(G(u)=\frac23(2-3u+u^3)\) for \(0\le u\le1\).
Define
\[
D=\sum_{1\le d\le M,\ d\notin A-A} G(d/M).
\]
The generator preserves the donor proofs and notices and adds
`innerNu_S_S_exact`: \(Q=B-2MD\), and
`sidon_Gram`: \(K^2\le PQ\).
Consequently, for \(R\ge4\), the exact budget is
\[
WB-K^2=2WMD+(PQ-K^2)+(W-P)Q.
\]
Each summand is nonnegative. This keeps all three sources of slack in one
account; the same deficit must not be charged twice.

## Explicit leapfrog certificate

For
\[
E=\{1\le d\le\lfloor M/2\rfloor:\ d\notin A-A\},
\]
the kernel satisfies \(G(d/M)\ge 5/12\). Therefore
\(|E|\ge q^2/100\) implies \(D\ge q^2/240\).

The scalar certificate `coefficient_094` uses
\(1.4142q^3\le M\le1.4143q^3\), \(k\le q^2+q+1\), and
\[
(kM)^2\le(q^4+2M/3)(M^2+4kM/3+1/3-2MD).
\]
It yields \(k\le q^2+(47/50)q+3\). The actual-set certificate
`sidon_weighted_094` discharges the scale and analytic assumptions
from the pinned donor for \(N\ge10^7\), leaving just the explicit
finite missing-count hypothesis. Its contrapositive is
`leapfrog_obstruction`.

In particular, any counterexample to the \(0.94\) bound with additive
constant \(3\) must miss fewer than \(0.01\sqrt N\) distances in the first
half-window. This is a strict narrowing of the target, **not** a proof
that all Sidon sets satisfy the missing-count premise. For sufficiently
large \(N\), the conditional estimate beats the baseline finite estimate
including its smaller additive constant.

## Next joint attack

1. Keep the exact owner and lag locations from the #152 switching port
   (PR #66). Derive many distinct missing distances, not just a count
   of missing representations.
2. Alternatively bound the actual Gram slack or the dual-norm slack
   in the displayed identity at the same scale; the necessary gain
   is of order \(N^{9/4}\) in this normalization.
3. Avoid the false shortcut that a continuous width mixture or a
   small observed finite slack proves a uniform lower bound.
   The zero-deficit scalar countermodel in the replay illustrates why
   the actual combinatorial input cannot be omitted.

## Reproduction

Run `bash research/renewal-deficit-port/verify.sh` with elan, git,
Python 3 and sufficient storage/network access. It clones the exact donor
in an isolated temporary directory, generates the adapter, builds it, and
checks the declared transitive axioms (only propext, Classical.choice,
Quot.sound allowed). No theorem imports from an unpinned donor checkout.

The independent rational replay exhausts the 216 Sidon subsets of
\([1,10]\), at widths 1--12 (2592 checks), verifies six scalar cutoffs,
and tests the empty and singleton boundaries and two falsifiers,
including a non-Sidon set and a synthetic scalar tuple. Both normal
and optimized Python modes pass. These are regression controls, not
asymptotic proofs.

Exact-head hosted CI is a separate gate; no merge or external submission
is authorized by this port.
