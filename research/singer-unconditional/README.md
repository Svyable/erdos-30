# Optional GPL-licensed Singer bridge

This is a separate **GPL-3.0-only** Lean subpackage. Its external
Singer proof is a pinned dependency; **no Singer axiom**, vendored
third-party source file, or main package license change is introduced.

Proof dependency: [xinjiegit/sidon-palomar](https://github.com/xinjiegit/sidon-palomar)
at commit `7a3e0ae77a4c83935bb146577005ef71b738f3b7`;
it contains the complete Singer prime-power proof, adapting
[d0d1/singer-theorem-lean](https://github.com/d0d1/singer-theorem-lean)
@ `0c890589afc58e8955a5d7c3a609daff6447da31`, by
David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz.

The new adapter preserves the exact `Erdos30.h` extremal function,
and (once independently built) proves

```lean
theorem Erdos30.singer_card_le_h_primePower (q : ℕ) (hq : IsPrimePow q) :
  q + 1 ≤ Erdos30.h (q * q + q + 1)
```

It also proves a uniform excess `>1/3` at these endpoints for `q≥2`.
All these are **classical** lower-bound facts, not new mathematics.
They do **not** imply the open Erdős #30 upper-bound conjecture.

Build from this directory (pinned toolchain):

```bash
lake exe cache get
lake build SingerUnconditional
lake env lean -DwarningAsError=true SingerBridge.lean
```

The current status is **unverified** until the exact-head workflow
passes and `#print axioms` shows only the permitted standard axioms.
No success status is borrowed from the external repository or from the
finite-gap module. The finite cyclic rotation to a smaller endpoint
remains a separate unproved implication.
