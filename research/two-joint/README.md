# Two-joint saturation spec (Erdős #30)

Backward from the Lean theorem we actually want: one fixed `ε > 0` such
that every sufficiently large integer Sidon set `A ⊆ [1, N]` satisfies

```
|A| ≤ √N + (2√2/3 − ε) · N^(1/4).
```

Not another catalogue of dead tactics. Two joints, same hypotheses, same
normalization (`ceiling`, `scale`, `score`, `Admissible` as in
`research/fang-ownership/UniformCeilingGap.lean`), no gap between them:

- **Joint 1 (inverse, OPEN).** Approaching the ceiling forces the
  endpoint **and middle** profiles and vanishing normalized difference
  defect: profile deviation `P → 0`, defect `d → 0`.
- **Joint 2 (joint count, OPEN).** Those profiles force a positive
  normalized defect. Count the short distances the middle must realize
  after the endpoints have spent their share, each distance spendable
  only once. If that joint count forces a deficit, that is the bridge.

The endpoint counterexample says exactly what not to do: endpoint
alignment alone does not force a cubic gap (sorted gap matching costs
`O(k^(5/2) log^3 k)`, not `Θ(k^3)`; exact replay at `k = 4095` is 4.90%
of the endpoint-matched cost). So `P` must include the middle, and the
middle count is in the theorem statement itself.

## Compression

`P ≥ 0` and `d ≥ 0` are independent interfaces — separate functions, no
defining equation, no hidden obstruction. Lean proves
(`TwoJoint.lean`, standard axioms, zero sorry):

1. `noJointSaturation_iff_uniformDefect` — no sequence `N → ∞` with
   `P → 0 ∧ d → 0` **iff** `∃ δ > 0`, eventually `P < δ → d ≥ δ`.
   Counterexample sequence at `δ = 1/(j+1)`, `N₀ = j`, squeeze.
2. `uniformDefect_of_joint2` — Joint 2 in uniform form on the admissible
   domain.
3. `target_of_joints` — Joint 1 + Joint 2 ⇒ `Target` with one fixed
   `ε > 0`, by the same counterexample sequence at `ε = 1/(j+1)`.

Qualitative joint saturation impossibility therefore *is* the uniform
gap; there is no compactness black box left to hide in. What remains is
exactly the mathematics: prove Joint 1 and Joint 2 for a concrete
`P` (endpoint+middle profile deviation) and `d` (normalized missing
short distances after endpoint spend).

## Labels

Conditional reduction / spec. Joint 1 and Joint 2 are explicit open
hypotheses in Lean, visibly unproved. **No coefficient is claimed.**
Not submission-ready under the full-unconditional gate; internal
research. The endpoint counterexample is written proof + integer
replay, not Lean-certified, novelty not established.

## Tao framing

Adjacent to Carter–O'Bryant–Tao (arXiv:2610.36207): a short
counterexample (endpoint alignment does not force a cubic gap) plus one
question — what hypothesis on the middle restores the cubic lower
bound? This file is the formal skeleton that question lives in: the
middle hypothesis is Joint 2, and the composition shows it is exactly
equivalent to the uniform `ε` below `2√2/3`, with no slack between the
qualitative and quantitative statements. Nothing sent.
