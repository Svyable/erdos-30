# Exact actual-difference capacity (candidate)

Claimed research slice: actual positive-difference bin capacity only.
Base: fc487316e3c21cca8128ff977e879c1b2ee5d3c8, Fang stress-test branch.
Sources: https://www.erdosproblems.com/30 ; https://hexagonmath.org/2612.01079v1 (adversarial preprint, not certified); research/fang-owner-mask/README.md.
Operating standard: https://github.com/Svyable/formal-conjectures/blob/e0f4f52c8ca8f5464fceb8a6f3974c707c1e92ce/AGENTS.md.

Target: a uniform fixed positive improvement below 2 sqrt(2)/3 in the N^(1/4) upper-error coefficient. This is not the full Erdős #30 conjecture.

Ranked gaps: (1) actual arithmetic/cross-scale incompatibility forcing a uniform normalized missing-moment gap below 1/12 on ceiling-approaching sequences, conditional on Fang Theorem 2.4 and its exact adapter; (2) verify that theorem and the profile inverse/normalization bridge, which cannot simply identify distinct definitions of D; (3) compose the coefficient reduction and audit the entire dependency closure. No gap is discharged here.

Finite candidate: for disjoint classes E and M of actual positive ordered pairs of a Sidon set, with differences in a common finite bin I, the distinct difference images consume exactly |E| + |M| slots. The complement has the remaining size. This is a supporting interface for arbitrary bins, not a new asymptotic estimate or a novelty claim. It applies to actual positive differences only: reflecting an endpoint difference can collide with a different short positive difference, so this interface cannot transfer disjointness through reflection. The Cook reflected-ownership and ownership-path burners are separate concurrent attacks.

Declarations: positiveDifferenceInjective_of_uniqueSums, ownership_capacity_exact, endpoint_demand_le_middle_capacity, in namespace Erdos30Ownership.

Verification: local pinned Lean 4.35.0-rc2, Mathlib 065356127b1dc0016f66b7283ce0ce2c4055aa55 (matches lake-manifest). The initial broad import was stopped; the narrower preliminary check yielded no diagnostic or exit status for approximately four minutes under severe resource pressure (over 22 GiB of swap used) and was stopped to avoid competing with other burners. The final file adds the explicit unique-sums bridge and has not been locally checked. No certification is claimed. Independent CI is configured to check this exact file and audit the three declarations. Replay: `lake env lean -DwarningAsError=true -DautoImplicit=false research/actual-difference-capacity/Ownership.lean`. Successful CI plus axiom audit is required before marking any declaration certified. No statement/solution file or solved status changed.
