# Joint parity capacity and semantic repair

The parent OwnerTransversal.lean at 0198501c1cd97f50f921c0ee1aa77d66ab0779a2
used the implication a-b=c-d for all four elements without excluding zero.
For a=b and c=d this forced a=c, hence A.card≤1. A green kernel audit of
those statements does not make them applicable to actual Sidon families.
legacy_zero_difference_collapse records the semantic defect. Replace it
by uniqueness of nonzero signed differences; {0,1,3} is a nonvacuous control.
No certification is inherited for the changed definitions or declarations.

For a single finite set P of ordered positive pairs in A, let D contain
their differences and S their sums. Both maps are injective under the
corrected Sidon property. Off-diagonal sums cannot be 2a for a∈A
(a three-term progression would repeat a nonzero difference). Moreover
sum and difference have identical parity. Therefore

  |P| ≤ min(|D_even|, |(S minus 2A)_even|)
      + min(|D_odd|,  |(S minus 2A)_odd|).

This is a joint capacity, not two unrelated bounds on different families.
S may already exclude sums used by other pairs; distinct owners cannot
double-spend a sum. Example A={0,1,3}, P={(0,1)}, D={1,2,4}, S={1,3,5}
has joint cap 1 versus unstratified cap 3. For P all three positive pairs,
D={1,2,3} and S={0,1,2,3,4,6}, diagonal removal leaves {1,3,4} and the
joint cap is attained, so a strict gap cannot be inferred universally.

Next flip: quantify both parity-stratified capacities on the same
near-extremal P_N profile and price removed bulk sums/differences against
the normalized v_N moment. The finite cap by itself need not yield
a uniform positive normalized gap; no coefficient improvement is claimed.
No grid optimization, no external action. Source candidate, exact-head
CI required; local Lean unavailable.

## Definition bridge and exact controls

The additional `sidonDiff_iff_sum_unique` theorem proves equivalence
with the usual unordered-sum Sidon condition, including repeated summands.
The corrected predicate accepts {0,1,3} and rejects {0,1,2}. Exact
kernel-evaluated controls give capacity 1 versus unstratified capacity 3,
and a genuine three-pair configuration attaining the joint bound.

The first dedicated run 48980184833 stopped before compiling because
its extra cache command passed nonexistent paths relative to the root.
The Lean setup step had already fetched the pinned dependency cache.
The redundant command is removed; the warning-as-error source compilation
and the enlarged fourteen-name axiom gate remain mandatory. Verification
belongs to the new exact head, never the parent definition.


## Actual-family deficit ledger

`OwnerProfileBridge.lean` adds a finite bridge toward the profile gate.
Its status is a Lean candidate until its dedicated exact-head audit passes.
The original fourteen declarations have a verified receipt at
897a53e24ea89eed82a59ab1b19f009b9d612773, run 48981605602; that receipt does
not certify this extension.

### Original target and exact transport

The original interface is a Sidon subset of the natural interval
Finset.Icc 1 N. The real casts occur in the final asymptotic inequality,
not in the carrier of the Sidon set. The new bridge imports the clean
Erdos30 module (not Challenge), proves the original unordered-sum
predicate equivalent to the guarded integer difference predicate on
A.image Nat.cast, preserves cardinality, and preserves the interval at
exactly the same N. No rescaling or rational approximation is involved.

### Actual owners, actual excluded sums

Let P(A,W) be all positive ordered pairs (x,y) from A with y-x in W.
For a genuine Sidon set,

  |P(A,W)| = |W intersect positiveDifferences(A)|.

Let Q be any positive ordered-pair family from the same A, with every
Q-difference outside W. Let S be any proposed sum band. Define

  T = S minus sums(Q) minus {2a : a in A};
  C(A,W,S,Q) = min(|W_even|, |T_even|)
            + min(|W_odd|,  |T_odd|);
  E(A,W,S) = #{p in P(A,W) : sum(p) not in S}.

The finite ledger is

  |W| <= |W minus positiveDifferences(A)| + C(A,W,S,Q) + E(A,W,S).

Proof: split the *actual* owners by membership of their sum in S.
Inside S, distinct pairs have distinct sums and distinct differences.
Their sums are disjoint from the actual Q-sums, since Q has no pair in
common with P. Diagonal sums are also unavailable. Apply the parity
capacity to these same inside pairs. Outside S, charge the owner to E.
Add the exact present/missing partition of W.

Consequently, if C + 2t <= |W|, at least one of the missing-difference
count and E is at least t. This is a quantitative, same-family disjunction;
the sum-band containment is no longer an unrecorded premise.

### Endpoint specialization

For W={l+N-r : l in L, r in R}, Q=L times R, and the original separation
B<r-l while every w in W satisfies w<=B, every Q-difference is outside W.
The theorem supplies these excluded sums automatically. The wrap
cardinality |W|=|L||R| is proved again using the repaired predicate, so no
proof status comes from the vacuous parent definition.

The resulting statement is

  |L||R| <= missingWrap + C(A,W,S,L times R) + E(A,W,S).

Both the difference demand and the removed cross-pair sums originate in
the same endpoint clusters of the same Sidon set.

### Controls and exact remaining wall

- Missing payment: A={0,1,3}, W={1,5}, Q={(0,3)}, S={1,3}.
  C=1, missing=1, E=0.
- Escape payment: A={0,1,3}, W={1,3}, Q={(1,3)}, S={1}.
  C=1, missing=0, E=1. Omitting E would falsely assert a missing difference.
- Saturation: A={0,1,3}, W={1,2,3}, Q=empty, S={1,3,4}.
  C=3, missing=0, E=0.

All three are exact kernel-evaluated controls, not a grid-search argument.

The analytic flip is now explicit: find S on each admissible profile
family so that C <= |W|-2 delta sqrt(N), and prove that E >= delta sqrt(N)
forces a fixed positive excess in the normalized V moment. Neither
condition has been proved. The finite lemma does not produce a uniform
epsilon, and choosing S without controlling E cannot resolve the gap.
This assembly is a finite proof mechanism, not a historical novelty claim.
