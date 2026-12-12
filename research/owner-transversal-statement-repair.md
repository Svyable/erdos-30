# Nonzero Sidon differences: statement repair

Source: PR #20 at 0198501c1cd97f50f921c0ee1aa77d66ab0779a2.
Status: statement repair with a dedicated named-declaration audit; consult the exact-head CI for pinned-toolchain certification.

The former IsSidonDiff quantified a-b=c-d without requiring a!=b.
Substituting a=b and c=d shows every two elements of A equal.
The old finite proofs therefore did not establish their intended scope
for actual Sidon sets with two or more elements. Their compilation or
axiom audit cannot repair that statement mismatch.

This change adds the essential nonzero condition and makes ordered
difference ownership unique. It proves equivalence with the standard
unordered sum formulation, including repeated summands, then repairs
the two affected proofs. It also proves exactly that the former
condition is equivalent to A being a subsingleton.

Controls include a genuine three-point Sidon set {0,1,3}, the failed
arithmetic progression {0,1,2}, the equal-sum perturbation {0,1,2,3},
and the diagonal counterexample on {0,1}. The five existing exported
owner-transversal lemmas and seven new declarations receive named
transitive-axiom audits in a dedicated workflow that checks the PR head.

This does not prove a uniform defect gap or a coefficient improvement.
The remaining mathematical input is a same-family lower bound pricing
bulk-touching owners against the normalized profile defect. No
difference-only construction or finite grid is used to claim that input.
The exact sum/difference equivalence removes a statement-level obstacle
before attempting that argument.

Reproduce: bash scripts/check-owner-transversal.sh.
A local Lean 4.33.1 compatibility replay compiled both files with
warnings treated as errors and printed all 12 standard-only axiom
reports. The repository's pinned Lean 4.35.0-rc2 exact-head CI is the
separate certification gate; cross-version replay does not replace it.
The direct Finset.Prod import removes an unused BigOperators dependency.
Two unused subset binders retain their hypotheses and positional API.

This audit covers OwnerTransversal and its explicit controls. It does
not transfer proof status to WrapOwnership or other definitions elsewhere
in the repository. Source changes are independent of outside code and
preserve the repository's prior attribution.
