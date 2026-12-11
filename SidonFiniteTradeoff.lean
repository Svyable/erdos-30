/-
  Erdős Problem #30 — quantitative finite tradeoff between pair moment,
  missing-difference moment, and collision moment, against the repo's
  exact `IsSidon` definition (vendored formal-conjectures sum form).

  WHY THIS FORM. The qualitative finite tests (unique owning pair,
  endpoint-owned gap vs middle wedge, three-edge forced fourth) are the
  Sidon property itself or immediate corollaries: every Sidon set passes
  them at every scale, they exclude no zero-defect candidate, and
  endpoint-location ownership does not distinguish Fang's non-Sidon
  examples (passing averaged difference constraints) from Sidon controls
  (D-term coordinator verdict, Dec 10). Landing them as a "solid half"
  would overclaim. The quantitative replacement landed here is the exact
  finite accounting identity/inequality those tests were shadows of:

    pairMoment + missingMoment ≤ weightTotal + collisionMoment,

  for every finite integer set `A`, window `H`, and nonnegative weights
  `w` on gaps `1 ≤ d ≤ H`, where `repCount A d` counts owning pairs of
  gap `d`, `missingMoment` is the weighted count of unowned gaps (the
  finite `D`-moment), and `collisionMoment` is the weighted
  multiply-owned count `∑ w d * C(repCount A d, 2)`. Equivalently
  `collisionMoment ≥ pairMoment + missingMoment − weightTotal`: any
  excess of pair-plus-missing moment over the weight budget is paid for
  in collisions. For Sidon `A` the collision moment vanishes and the
  inequality is an equality `pairMoment + missingMoment = weightTotal`.

  INTERFACE. This is the finite tradeoff a D-gap argument must consume:
  a profile/size-excess lower bound on `pairMoment` together with a
  missing-moment lower bound forces a collision lower bound, which
  Sidon sets cannot pay; conversely averaged difference constraints
  that force `pairMoment + missingMoment > weightTotal` certify
  non-Sidon-ness quantitatively, which qualitative ownership location
  cannot. It does NOT by itself lower-bound the missing moment for
  Sidon sets, prove a D-gap, or improve any coefficient; the uniform
  theorem `∃ ε > 0, ∀ᶠ N, h N ≤ √N + (2√2/3 − ε) * N^(1/4)` still
  needs the quantitative profile input plus inverse completeness.
  Internal research infrastructure only; Erdős #30 is not solved or
  advanced in bound by this module alone.

  Toolchain: leanprover/lean4:v4.35.0-rc2 (repo `lean-toolchain`).
-/
module

public import Erdos30
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace FiniteTradeoff

/-- Number of owning pairs of gap `d` in `A`: `#{x ∈ A : x + d ∈ A}`.
This is `R_A(d)` in the collision statistic `∑_d C(R_A(d), 2)`. -/
def repCount (A : Finset ℤ) (d : ℤ) : ℕ :=
  (A.filter fun x => x + d ∈ A).card

/-- Weighted pair moment over gaps `1 ≤ d ≤ H`: `∑ w d * R_A(d)`. -/
def pairMoment (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, w d * (repCount A d : ℝ)

/-- Weighted missing-difference moment over gaps `1 ≤ d ≤ H`:
`∑_{d : R_A(d) = 0} w d`. The finite `D`-moment. -/
def missingMoment (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, (if repCount A d = 0 then w d else 0)

/-- Weighted collision (multiply-owned) moment over gaps `1 ≤ d ≤ H`:
`∑ w d * C(R_A(d), 2)`. -/
noncomputable def collisionMoment (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H,
    w d * ((repCount A d : ℝ) * ((repCount A d : ℝ) - 1) / 2)

/-- Total weight budget over gaps `1 ≤ d ≤ H`: `∑ w d`. -/
def weightTotal (H : ℤ) (w : ℤ → ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, w d

/-- Per-gap accounting: for nonnegative weight `w` and representation
count `r`, `w * r + (w if r = 0) ≤ w + w * C(r, 2)`, with equality
iff `r ≤ 2`. The excess of pairs-plus-missing over budget at a single
gap is paid in collisions at that gap. -/
theorem per_gap_tradeoff {w : ℝ} (hw : 0 ≤ w) (r : ℕ) :
    w * (r : ℝ) + (if r = 0 then w else 0) ≤
      w + w * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
  rcases r with _ | _ | r
  · simp
  · simp
  · have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hcast : ((r + 2 : ℕ) : ℝ) = (r : ℝ) + 2 := by push_cast; ring
    simp only [show ¬ (r + 2 = 0) by omega, ↓reduceIte]
    rw [hcast]
    nlinarith [mul_nonneg hw (mul_nonneg hr (show (0 : ℝ) ≤ (r : ℝ) + 1 by linarith))]

/-- **Finite tradeoff (main statement).** For every finite integer set
`A`, window `H`, and weights `w` nonnegative on `1 ≤ d ≤ H`:

  `pairMoment A H w + missingMoment A H w
     ≤ weightTotal H w + collisionMoment A H w`.

No Sidon hypothesis: this holds for arbitrary `A`, which is what makes
the collision term a quantitative non-Sidon certificate. -/
theorem pair_add_missing_le_weight_add_collision
    (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ)
    (hw : ∀ d ∈ Finset.Icc 1 H, 0 ≤ w d) :
    pairMoment A H w + missingMoment A H w ≤
      weightTotal H w + collisionMoment A H w := by
  unfold pairMoment missingMoment weightTotal collisionMoment
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d hd => ?_
  exact per_gap_tradeoff (hw d hd) (repCount A d)

/-- Joint-bound form: the collision moment pays for any excess of
pair-plus-missing moment over the weight budget. Given a size-excess /
endpoint-profile lower bound on `pairMoment` and a missing-moment
lower bound, this lower-bounds multiply-owned count — the quantitative
test qualitative ownership location cannot perform. -/
theorem collision_ge_excess
    (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ)
    (hw : ∀ d ∈ Finset.Icc 1 H, 0 ≤ w d) :
    pairMoment A H w + missingMoment A H w - weightTotal H w ≤
      collisionMoment A H w := by
  have h := pair_add_missing_le_weight_add_collision A H w hw
  linarith

/-- Excess form: if the pair moment exceeds the weight budget by `t`,
collisions are at least `t` plus the full missing moment. -/
theorem collision_ge_of_pair_excess
    (A : Finset ℤ) (H : ℤ) (w : ℤ → ℝ) {t : ℝ}
    (hw : ∀ d ∈ Finset.Icc 1 H, 0 ≤ w d)
    (hexcess : weightTotal H w + t ≤ pairMoment A H w) :
    t + missingMoment A H w ≤ collisionMoment A H w := by
  have h := pair_add_missing_le_weight_add_collision A H w hw
  linarith

/-- Unique owning pair, from the repo's pinned sum-form `IsSidon`:
a positive gap in a Sidon set has at most one owning pair. This is the
Sidon definition in difference form — zero content beyond Sidon, kept
only as the brick that kills the collision moment below. -/
theorem repCount_le_one_of_isSidon {A : Finset ℤ}
    (hA : IsSidon (A : Set ℤ)) {d : ℤ} (hd : 0 < d) :
    repCount A d ≤ 1 := by
  rw [repCount, Finset.card_le_one]
  intro x hx y hy
  rw [Finset.mem_filter] at hx hy
  -- Sum equality `(x + d) + y = (y + d) + x`; Sidon identifies the pairs.
  have hsum : (x + d) + y = (y + d) + x := by ring
  have hxA : x ∈ (A : Set ℤ) := hx.1
  have hxdA : x + d ∈ (A : Set ℤ) := hx.2
  have hyA : y ∈ (A : Set ℤ) := hy.1
  have hydA : y + d ∈ (A : Set ℤ) := hy.2
  rcases hA (x + d) hxdA (y + d) hydA y hyA x hxA hsum with ⟨h1, -⟩ | ⟨h1, -⟩
  · omega
  · omega

/-- Sidon sets pay no collisions: the collision moment vanishes. -/
theorem collisionMoment_eq_zero_of_isSidon {A : Finset ℤ}
    (hA : IsSidon (A : Set ℤ)) (H : ℤ) (w : ℤ → ℝ) :
    collisionMoment A H w = 0 := by
  unfold collisionMoment
  refine Finset.sum_eq_zero fun d hd => ?_
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hr := repCount_le_one_of_isSidon hA hdpos
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with h | h <;> simp [h]

/-- Sidon accounting equality: for Sidon `A` and arbitrary weights,
`pairMoment + missingMoment = weightTotal` exactly. Every unit of
weight budget is spent either on an owned gap's unique pair or on a
missing gap; a D-gap proof must therefore come from a quantitative
profile bound on one side of this identity, not from ownership
patterns. -/
theorem sidon_pair_add_missing_eq_weight {A : Finset ℤ}
    (hA : IsSidon (A : Set ℤ)) (H : ℤ) (w : ℤ → ℝ) :
    pairMoment A H w + missingMoment A H w = weightTotal H w := by
  unfold pairMoment missingMoment weightTotal
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := (Finset.mem_Icc.mp hd).1
  have hr := repCount_le_one_of_isSidon hA hdpos
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with h | h <;> simp [h]

#print axioms FiniteTradeoff.per_gap_tradeoff
#print axioms FiniteTradeoff.pair_add_missing_le_weight_add_collision
#print axioms FiniteTradeoff.collision_ge_excess
#print axioms FiniteTradeoff.collision_ge_of_pair_excess
#print axioms FiniteTradeoff.repCount_le_one_of_isSidon
#print axioms FiniteTradeoff.collisionMoment_eq_zero_of_isSidon
#print axioms FiniteTradeoff.sidon_pair_add_missing_eq_weight

end FiniteTradeoff
