# Cyclic-hole bridge for Erdős #30 (draft)

Base: `Svyable/erdos-30` main commit `0a4075a5d7a265186bdb8613768003dd4990fc97`.
Lean: `research/bose-gap/CyclicGap.lean`, source-free finite lemma (no external Singer code copied).

## Exact theorem

For `m > 0`, `A : Finset (ZMod m)`, and `k = A.card` with
`k*(k-1)<m`, there exists a rotation `u : ZMod m` such that
`(a+u).val ≥ k-1` for all `a∈A`.
If `A` additionally satisfies the **modular** Sidon predicate
`IsSidon (A:Set (ZMod m))`, the shifted integer representatives form
an ordinary Sidon set `B ⊆ [1,m-k+1]` of cardinality `k`.

Proof: the forbidden translations are included in the image of
`A × range(k-1)`, a set of size at most `k(k-1)`.
Not all `m` translations are forbidden.
The integer unwrapping preserves cardinality and transports
any ordinary additive collision into an additive collision in `ZMod m`.

## Bridge and exact missing implication

The existing `SingerCore.lean` theorem
`exists_sidon_card_prime` constructs an **ordinary-integer**
Sidon set of `p` points in `[1,p²-1]` from discrete logs in
`GF(p²)`. It does *not* export the stronger, necessary **modular**
Sidon property of the actual exponents.

Required next bridge (not supplied by this PR):

```lean
theorem exists_bose_modular {p : ℕ} (hp : p.Prime) :
    ∃ A : Finset (ZMod (p^2-1)),
      A.card = p ∧ IsSidon (A : Set (ZMod (p^2-1)))
```

Once this is proved, the finite theorem produces
`h(p²-p) ≥ p` for all primes `p ≥ 2`. Since primes are unbounded,
`limsup (h(N)-√N) ≥ 1/2`. The mathematics is classical construction
plus deterministic compression; it does **not** imply the Erdős #30
`O_ε(N^ε)` upper bound.

## Counterexample: ordinary Sidon does not imply modular Sidon

`A={0,1,3}` is Sidon in the integers but not modulo 5:
`3+3 ≡ 0+1 (mod 5)`.
Thus merely passing the already proved integer Bose theorem to the
compression lemma would be a logical error.

## Verification ledger

- Lean source deliberately does not contain `sorry`, `admit`, or custom axioms.
- `#print axioms` requested for both theorems.
- Strict `lake env lean -DwarningAsError=true` CI provided; a clean job result,
  not the code's appearance, certifies acceptance.
- No claim here that the public open conjecture is resolved.
