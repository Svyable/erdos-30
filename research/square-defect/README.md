# Erdős #30: square-defect adapter (December 12, 2026)

**Status: conditional reduction plus exact unconditional algebra; #30 remains OPEN.**

Base: `Svyable/erdos-30` main `0a4075a5d7a265186bdb8613768003dd4990fc97`. Pinned Lean 4.35.0-rc2 / Mathlib v4.35.0-rc2. There are no apologies, custom axioms or proof placeholders in the new Lean source.

## Exact finite gate

For fixed N>0, E>=0, assume the **actual universal Sidon geometry statement**:

```
  for every A ⊆ {1,...,N} with IsSidon A:
      (card A)^2 ≤ N+E.
```

Then Lean's `universal_square_budget_to_h` gives

```
  h N ≤ sqrt(N) + E/sqrt(N).
```

This statement is not the geometric inequality: the inequality is visibly an **input**.

The unconditional `square_error_factorization` and `linear_error_of_square_error` show that an **absolute** square error controls the absolute linear error:

```
  |h(N)^2 - N| = |h(N)-sqrt(N)| * (h(N)+sqrt(N)).
```

For the upper half of #30, the *open mathematical bridge* is: for every ε>0, there exists Cε≥0 and Nε such that every actual Sidon A⊆[1,N], N≥Nε, satisfies

```
  (card A)^2 ≤ N + Cε * N^(1/2+ε).
```

This would give `h N ≤ sqrt(N)+Cε*N^ε`. The statement is **not proved** here. It encodes the same scale as the sought upper bound, not a new bound.

For the FULL #30, separately establish the lower-side uniform estimate

```
  ∀ ε>0, ∃ Cε, eventually sqrt(N)-h(N) ≤ Cε*N^ε.
```

Classical `h(N) ~ sqrt(N)` (already formalized elsewhere in this repo) does not discharge it.

## Non-duplication and falsification

- `E=0` cannot hold universally: already the Sidon set {1,2} in [1,3] has card²=4>3. The stronger base-field Bose–Chowla witnesses also have h(p²−1)≥p.
- Pointwise true for N=0 needs special handling because division by sqrt(N) is not allowed. The Lean theorem requires N>0.
- A bound on an average of Sidon sets is *not* the universal input.
- Prior owner, anchored, middle and profile results in this repository and draft #150 in `Svyable/unsolved-math-lab` do not currently supply this uniform square budget.
- This is a mechanism / contract, not a claimed improvement on the October 2026 Carter–O'Bryant–Tao exponent-1/4 upper bound (https://arxiv.org/abs/2610.36207), and not a solution or priority claim.

## Verification

```sh
lake exe cache get
lake build Erdos30
lake env lean -DwarningAsError=true research/square-defect/SquareDefect.lean
```

The Lean file includes `#print axioms` audits for each named theorem; the dedicated workflow insists on the standard three Lean axioms only.
