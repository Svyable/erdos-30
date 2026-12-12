/-
  Erdős #30 — Joint 2 gap-pair (triple) budget: exact injection,
  profile-scale wall (research, internal; NO ε, NO δ, NO D-gap,
  NO coefficient claimed).

  Backwards induction from the apex.  Assume a uniform ε gap below
  the symmetric-smoothing floor `2√2/3`.  Joint 1 forces every
  near-extremal Sidon set onto the smoothing profile; Joint 2 must
  exhibit a shape that profile-shaped endpoints plus middle cannot
  jointly realise.  The candidate shape tested here is the first
  higher-arity one not already in the stack (anchored windows #36,
  sharper budget #37, threshold #39, mixed sum-lag #56, ordered
  windows #57, dual prices #58, frontier #59/#61, private-witness
  circuits #60): the *gap pair* of a triple.

  For a triple `a < b < c` in a Sidon set, the unordered gap pair
  `{b - a, c - b}` determines the triple exactly
  (`gapPair_injOn_triples`): equal ordered gaps collide on the
  first gap's owner pair; swapped gaps collide on the span owner
  pair and then on the reflected interior pair `b + b' = a + c`.
  Hence triples inject into gap-pair space, and a Sidon set inside
  `[0, W]` satisfies

      #{triples} ≤ (W / 2) * W          (`triple_card_le`)

  since `2 * min gap ≤ span ≤ W`.  Joint endpoint/middle form:
  triples closing inside an endpoint window `[0, W]` and separated
  cross triples `a < b ≤ W < c` with `c - b > W` land in disjoint
  regions of gap-pair space (`max gap ≤ W` versus `max gap > W`),
  so their counts add inside one budget `W * N`
  (`joint_triple_card_le`).

  Verdict [Lean + exact-computation]: EXACT WALL, candidate killed
  at profile scale.  The injection is sharp as a finite statement
  (boundary controls below), but the budget is profile-blind:
  on Erdős–Turán / two-block-ruler families `check.py` measures
  `#{triples} / ((N/2) * N) ≈ 1/(3√N) → 0` and the joint ratio
  `→ 0` likewise.  Written scaling (README): an `r`-point
  gap-tuple budget has capacity `≍ W^(r-1)` against profile count
  `≍ W^(r-1) / N^((r-2)/2)`, so pair arity `r = 2` is the unique
  binding arity; no higher-arity gap-tuple counting alone can
  supply Joint 2.  The flip must stay at pair level with location
  (anchored/ordered-window line), not arity.

  Labels: [Lean] theorems below; [exact-computation] `check.py`;
  [written] arity scaling in README; [open] Joint 1 profile and
  the pair-level Joint 2 defect.  Definition hygiene: standard
  unordered-sum Sidon predicate on `Finset ℕ` (non-vacuity witness
  and progression rejection proved), not the degenerate difference
  predicate repaired in PRs #48/#51–#54.  Internal research only;
  not submission-ready, no coefficient claimed.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Joint2GapPair

/-- Standard Sidon property, unordered-sum form. -/
def IsSidonSum (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Ordered triples `a < b < c` drawn from `A`. -/
def triples (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A).filter fun t => t.1 < t.2.1 ∧ t.2.1 < t.2.2

/-- The unordered gap pair of a triple, as `(min gap, max gap)`. -/
def gapPair (t : ℕ × ℕ × ℕ) : ℕ × ℕ :=
  (min (t.2.1 - t.1) (t.2.2 - t.2.1), max (t.2.1 - t.1) (t.2.2 - t.2.1))

theorem mem_triples {A : Finset ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ triples A ↔
      t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2 ∈ A ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2 := by
  simp [triples, Finset.mem_filter, Finset.mem_product, and_assoc]

/-- Non-vacuity witness: a genuine Sidon set of size `6`. -/
theorem sidon_witness : IsSidonSum {0, 1, 4, 10, 12, 17} := by
  unfold IsSidonSum
  decide

/-- The definition rejects a 3-term progression. -/
theorem not_sidon_witness : ¬ IsSidonSum {0, 1, 2} := by
  unfold IsSidonSum
  decide

/-- Boundary control: the witness has exactly `20 = C(6,3)` triples. -/
theorem triples_witness_card : (triples {0, 1, 4, 10, 12, 17}).card = 20 := by
  decide

/-- **Gap-pair injection.**  On triples of a Sidon set the unordered
gap pair is injective: a triple is recovered from `{b-a, c-b}`.
Ordered-equal gaps collide on the owner pair of the first gap;
swapped gaps collide on the span owner pair, and the two interior
points then form a reflected pair with the same sum as the span
pair unless the gaps are equal, in which case the triples agree. -/
theorem gapPair_injOn_triples {A : Finset ℕ} (hA : IsSidonSum A) :
    Set.InjOn gapPair (triples A : Set (ℕ × ℕ × ℕ)) := by
  intro t ht t' ht' hEq
  rw [Finset.mem_coe, mem_triples] at ht ht'
  obtain ⟨ha, hb, hc, hab, hbc⟩ := ht
  obtain ⟨ha', hb', hc', hab', hbc'⟩ := ht'
  -- Abbreviate the gaps.
  set x := t.2.1 - t.1 with hx
  set y := t.2.2 - t.2.1 with hy
  set x' := t'.2.1 - t'.1 with hx'
  set y' := t'.2.2 - t'.2.1 with hy'
  have hmin : min x y = min x' y' := congrArg Prod.fst hEq
  have hmax : max x y = max x' y' := congrArg Prod.snd hEq
  have hcases : (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
    omega
  -- Coordinate identities from the strict inequalities.
  have hbx : t.2.1 = t.1 + x := by omega
  have hcy : t.2.2 = t.2.1 + y := by omega
  have hbx' : t'.2.1 = t'.1 + x' := by omega
  have hcy' : t'.2.2 = t'.2.1 + y' := by omega
  rcases hcases with ⟨hxx, hyy⟩ | ⟨hxy, hyx⟩
  · -- Same ordered gaps: first-gap owners coincide.
    have hsum : t.1 + t'.2.1 = t'.1 + t.2.1 := by omega
    rcases hA t.1 ha t'.2.1 hb' t'.1 ha' t.2.1 hb hsum with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- a = a', b' = b, hence c = c'.
      have : t.2.2 = t'.2.2 := by omega
      exact Prod.ext h1 (Prod.ext h2.symm this)
    · -- a = b, impossible.
      omega
  · -- Swapped gaps: span owners coincide.
    have hspan : t.1 + t'.2.2 = t'.1 + t.2.2 := by omega
    rcases hA t.1 ha t'.2.2 hc' t'.1 ha' t.2.2 hc hspan with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · -- a = a', c' = c.  Interior points are reflections.
      by_cases hxy_eq : x = y
      · have hb_eq : t.2.1 = t'.2.1 := by omega
        exact Prod.ext h1 (Prod.ext hb_eq h2.symm)
      · have hrefl : t.2.1 + t'.2.1 = t.1 + t.2.2 := by omega
        rcases hA t.2.1 hb t'.2.1 hb' t.1 ha t.2.2 hc hrefl with
          ⟨g1, -⟩ | ⟨g1, -⟩ <;> omega
    · -- a = c, impossible.
      omega

/-- **Triple budget.**  A Sidon set inside `[0, W]` has at most
`(W / 2) * W` triples: gap pairs inject into
`[1, W/2] × [1, W]`, using `2 * min gap ≤ span ≤ W`. -/
theorem triple_card_le {A : Finset ℕ} {W : ℕ} (hA : IsSidonSum A)
    (hW : ∀ a ∈ A, a ≤ W) :
    (triples A).card ≤ (W / 2) * W := by
  have hmaps : ∀ t ∈ triples A,
      gapPair t ∈ Finset.Icc 1 (W / 2) ×ˢ Finset.Icc 1 W := by
    intro t ht
    rw [mem_triples] at ht
    obtain ⟨ha, hb, hc, hab, hbc⟩ := ht
    have hcW := hW t.2.2 hc
    rw [Finset.mem_product]
    constructor <;> simp only [Finset.mem_Icc, gapPair] <;> omega
  calc (triples A).card
      ≤ (Finset.Icc 1 (W / 2) ×ˢ Finset.Icc 1 W).card :=
        Finset.card_le_card_of_injOn gapPair hmaps
          (gapPair_injOn_triples hA)
    _ = (W / 2) * W := by
        rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
        have h1 : W / 2 + 1 - 1 = W / 2 := by omega
        have h2 : W + 1 - 1 = W := by omega
        rw [h1, h2]

/-- Triples closing inside the endpoint window `[0, W]`. -/
def endpointTriples (A : Finset ℕ) (W : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples A).filter fun t => t.2.2 ≤ W

/-- Separated cross triples: `a < b ≤ W < c` with the long gap
`c - b > W` (endpoint pair, middle point beyond one full window). -/
def crossTriples (A : Finset ℕ) (W : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (triples A).filter fun t => t.2.1 ≤ W ∧ W < t.2.2 - t.2.1

/-- **Joint endpoint/middle triple budget.**  Endpoint triples and
separated cross triples occupy disjoint regions of gap-pair space
(`max gap ≤ W` versus `max gap > W`), and both inject, so their
counts add inside the single budget `W * N` for `A ⊆ [0, N]`.
This is the exact joint statement whose profile-scale content
`check.py` kills: both sides are `o(W * N)` on profile families. -/
theorem joint_triple_card_le {A : Finset ℕ} {W N : ℕ}
    (hA : IsSidonSum A) (hN : ∀ a ∈ A, a ≤ N) :
    (endpointTriples A W).card + (crossTriples A W).card ≤ W * N := by
  -- The union injects into `[1, W] × [1, N]`: min gap `≤ W` on both
  -- parts (endpoint: span `≤ W`; cross: first gap `b - a ≤ W`),
  -- max gap `≤ N` (span `≤ N`), and the parts are disjoint because
  -- endpoint max gap `≤ W <` cross max gap.  Formally: bound each
  -- part by its region and add; regions are disjoint subsets of
  -- `[1, W] × [1, N]` split at `max gap = W`.
  have hinj := gapPair_injOn_triples hA
  have hsub_e : endpointTriples A W ⊆ triples A :=
    Finset.filter_subset _ _
  have hsub_c : crossTriples A W ⊆ triples A :=
    Finset.filter_subset _ _
  -- Region for endpoint triples: `[1, W] × [1, W]`.
  have hmaps_e : ∀ t ∈ endpointTriples A W,
      gapPair t ∈ Finset.Icc 1 W ×ˢ Finset.Icc 1 W := by
    intro t ht
    rw [endpointTriples, Finset.mem_filter, mem_triples] at ht
    obtain ⟨⟨ha, hb, hc, hab, hbc⟩, hcW⟩ := ht
    rw [Finset.mem_product]
    constructor <;> simp only [Finset.mem_Icc, gapPair] <;> omega
  -- Region for cross triples: `[1, W] × [W+1, N]`.
  have hmaps_c : ∀ t ∈ crossTriples A W,
      gapPair t ∈ Finset.Icc 1 W ×ˢ Finset.Icc (W + 1) N := by
    intro t ht
    rw [crossTriples, Finset.mem_filter, mem_triples] at ht
    obtain ⟨⟨ha, hb, hc, hab, hbc⟩, hbW, hgap⟩ := ht
    have hcN := hN t.2.2 hc
    rw [Finset.mem_product]
    constructor <;> simp only [Finset.mem_Icc, gapPair] <;> omega
  have hcard_e : (endpointTriples A W).card ≤ W * W := by
    calc (endpointTriples A W).card
        ≤ (Finset.Icc 1 W ×ˢ Finset.Icc 1 W).card :=
          Finset.card_le_card_of_injOn gapPair hmaps_e
            (hinj.mono (Finset.coe_subset.mpr hsub_e))
      _ = W * W := by simp [Finset.card_product]
  have hcard_c : (crossTriples A W).card ≤ W * (N - W) := by
    calc (crossTriples A W).card
        ≤ (Finset.Icc 1 W ×ˢ Finset.Icc (W + 1) N).card :=
          Finset.card_le_card_of_injOn gapPair hmaps_c
            (hinj.mono (Finset.coe_subset.mpr hsub_c))
      _ = W * (N - W) := by
          rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
          have h1 : W + 1 - 1 = W := by omega
          have h2 : N + 1 - (W + 1) = N - W := by omega
          rw [h1, h2]
  -- `W * W + W * (N - W) ≤ W * N`, also when `W > N` (then the
  -- cross region is empty and `W * W` alone need not fit; but if
  -- `W > N` every triple is an endpoint triple and the sharper
  -- `triple_card_le` bound `(N/2) * N ≤ W * N` applies instead).
  by_cases hWN : W ≤ N
  · have : W * W + W * (N - W) = W * N := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' hWN]
    omega
  ·
    have hcross_empty : crossTriples A W = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro t ht
      rw [crossTriples, Finset.mem_filter, mem_triples] at ht
      obtain ⟨⟨ha, hb, hc, hab, hbc⟩, hbW, hgap⟩ := ht
      have hcN := hN t.2.2 hc
      omega
    have hend_le : (endpointTriples A W).card ≤ (triples A).card :=
      Finset.card_le_card hsub_e
    have htriple := triple_card_le hA hN
    rw [hcross_empty, Finset.card_empty, Nat.add_zero]
    calc (endpointTriples A W).card ≤ (N / 2) * N := le_trans hend_le htriple
      _ ≤ W * N := Nat.mul_le_mul_right N (by omega)

/-- Boundary saturation control: `A = {0, 1, 3}`, `W = 3` has one
triple with gap pair `(1, 2)`; the budget `(3/2) * 3 = 3` is not
attained, and the missing gap pairs `(1,1)` (3-term progression,
forbidden) and `(1,3)` (span `4 > W`) are exactly the two
obstructions named in the README. -/
theorem boundary_control :
    triples {0, 1, 3} = {(0, 1, 3)} ∧ gapPair (0, 1, 3) = (1, 2) := by
  constructor <;> decide

/-- Falsifier control: without the Sidon hypothesis the injection
fails.  In `A = {0, 1, 2, 3}` the triples `(0,1,3)` and `(0,2,3)`
share the gap pair `(1, 2)`. -/
theorem gapPair_not_inj_without_sidon :
    gapPair (0, 1, 3) = gapPair (0, 2, 3) ∧ (0, 1, 3) ≠ (0, 2, 3) := by
  decide

#print axioms gapPair_injOn_triples
#print axioms triple_card_le
#print axioms joint_triple_card_le
#print axioms sidon_witness
#print axioms not_sidon_witness
#print axioms triples_witness_card
#print axioms boundary_control
#print axioms gapPair_not_inj_without_sidon

end Joint2GapPair
