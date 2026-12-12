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
