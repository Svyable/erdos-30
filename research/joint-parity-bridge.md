# Joint parity capacity for actual Sidon owners

## Exact statement

Let `A` be a finite set of integers with unique nonzero ordered differences.
Let `P` be any family of pairs `(x,y)` with `x<y` in `A`. Suppose all differences
`y-x` belong to a finite slot set `D`, and all sums `x+y` belong to `S`.

Write `D_r`, `S_r` for the parity classes, `r=0,1`. Then

```text
|P| <= min(|D_0|, |S_0|) + min(|D_1|, |S_1|).

2|P| + ||D_0|-|S_0|| + ||D_1|-|S_1|| <= |D| + |S|.
```

The second formula uses ordinary absolute value around each cardinality
difference. Lean encodes it by the sum of the two natural truncated differences.

Named declarations in `OwnerTransversalFixed.lean`:

- `isSidonDiff_iff_sum`: exact equivalence to the standard unordered-sum
  predicate, with repeated summands included.
- `pair_window_card_le_parity_joint`: the first inequality.
- `jointParityCapacity_balance`: exact capacity/mismatch conservation.
- `pair_parity_defect`: the second inequality.

## Mechanism

A positive owner consumes a unique difference slot and a unique sum slot.
The coordinate change `(x,y) -> (y-x,x+y)` lands on the index-two integer
sublattice where the two coordinates have equal parity. Match the slots within
each parity class before adding their capacities. Separate total capacities
forget this restriction.

For example, `D={1,3}` and `S={2,4}` each have two slots, but the joint
capacity is zero. This is a finite obstruction, not a Sidon construction.

## Stronger actual-set cut: reserve diagonal sums

Every positive owner sum avoids every diagonal sum `2a`, `a in A`.
This uses the Sidon hypothesis on the **same** set: an equality
`x+y=2a` would identify the unordered pairs `{x,y}` and `{a,a}`, contradicting
`x<y`.

The new declarations `pair_window_card_le_parity_diagonal` and
`pair_parity_diagonal_defect` replace `S` by `S minus 2A`:

```text
|P| <= parityCapacity(D, S minus 2A)

2|P| + mismatch(D, S minus 2A) + |S intersect 2A| <= |D| + |S|.
```

The last term counts actual forbidden sum slots; it is not an assumed analytic
penalty. For the valid Sidon set `A={0,1,3}`, let `P` contain all three
increasing pairs, `D={1,2,3,4}`, and `S={0,1,2,3,4,6}`.
The parity-only capacity is four, but reserving `2A={0,2,6}` reduces it to three.
The actual three owners attain the refined capacity. Both the arithmetic
example and the Sidon hypothesis are checked in Lean.

## Definition repair and controls

The parent difference predicate permitted
zero differences and required equality up to swapping their ordered owners.
Comparing `x-x=y-y` forces `x=y`. The reproduced `OldSidon` predicate
therefore admits only empty sets and singletons. Its prior certificates do not
certify a nontrivial Sidon theorem.

The repaired predicate excludes zero differences and requires identical ordered
owners. The equivalence theorem now certifies its relation to sum-Sidon, rather
than inferring correctness from one test case.

Lean controls include the valid four-point set `{0,1,4,6}`; changing its final
element to `5` repeats the difference `1` and violates Sidon. The exact replay
checks every subset of `{-4,...,4}` using independent unordered-sum and
ordered-difference tests, then every pair subfamily of every admitted Sidon set.
It also checks the empty boundary, the old-predicate failure, and a strict joint
capacity obstruction. Its guards remain active under `python -O`.

## Exact wall

This is an unconditional finite bound. It does not prove a uniform
near-extremal defect or an improved asymptotic coefficient for Erdős #30.

The actual Sidon set `A={0,1,3}`, pair family `P={(0,1),(1,3)}`,
`D={1,2}`, and `S={1,4}` saturate the parity capacity. Thus parity compatibility
alone cannot justify a universal positive loss. Contiguous slot intervals can
also have almost balanced parity classes.

To cross the remaining bridge, derive a scale-uniform diagonal-plus-mismatch loss, or a stronger
joint arithmetic cut, on the actual near-extremal owner family while controlling
the sum and difference slot budgets simultaneously. The exact diagonal term can be zero when its reserved slots lie outside `S`,
so its mere presence is not a uniform lower bound. No such estimate is assumed
or claimed in these Lean declarations.

## Evidence protocol

The dedicated workflow checks the exact PR head, compiles with
`-DwarningAsError=true`, audits all twenty-three named declarations against
`propext`, `Classical.choice`, and `Quot.sound`, and runs the exact replay
normally and with `python -O`. The source forbids proof escape tokens.

The toolchain is Lean `v4.35.0-rc2`; the existing manifest pins Mathlib at
`065356127b1dc0016f66b7283ce0ce2c4055aa55`.

This file records a proof plan and exact scope. A successful workflow at an
immutable commit is the compilation evidence; a pending run is not a certificate.
No historical novelty claim is made for the finite counting mechanism.
