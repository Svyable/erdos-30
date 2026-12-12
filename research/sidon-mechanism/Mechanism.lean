/-
  Erdős #30 — Svyable Sidon mechanism, assembled (Dec 12, 2026)
  (research, internal; NO ε, NO δ, NO D-gap, NO coefficient for #30
  claimed; NOT submission-ready).

  This file assembles, in one namespace with one set of definitions,
  the finite mechanism proved across the merged Joint-2 stack, and
  composes it with the two-joint spec.  Provenance (all merged to
  `main` before this file; proof bodies restated/adapted, not
  imported, because the research files are not library modules):

  * Anchored window `J` (PR #36, `research/joint2-anchored/`):
    `J ≤ |S|·W`, pair-multiplicity identity, lag-multiset blindness
    witness.
  * Sharper anchored budget (PR #37, `research/joint2-anchored-sharp/`):
    `J_mid ≤ B := Σ_{d∈[1,W]\spent} M_d`, exact slack split
    `B = J_mid + unseen + locgap`.
  * Threshold budget (PR #39, `research/joint2-threshold/`): master
    per-lag cap, strip and weighted instances, occupancy cap
    `C(M_d,2) ≤ W−d`, cluster floor `floor ≤ B` and the demand
    threshold no-go.
  * Middle budget (PR #35/#30, `research/joint2-middle/`):
    spend-once `e_L + e_R + q + slack = W`, shortfall dichotomy,
    block/width pricing.
  * Two-joint spec (PR #28, `research/two-joint/`): qualitative
    joint saturation ⇔ uniform defect; Joint 1 + Joint 2 ⇒ Target.

  NEW in this assembly (the bridges between the pieces, proved here):

  1. `spentDiffs_eq_union_shortDiffs` / `card_spentDiffs`: the sharp
     budget's spent set IS the middle budget's endpoint spend:
     `spent = Δ⁺_{≤W}(L) ∪ Δ⁺_{≤W}(R)`, disjoint, so
     `|spent| = e_L + e_R` and the unspent domain has exact size
     `|( [1,W] \ spent )| = q + slack` (`card_unspent_eq`): the
     anchored budget sums `M_d` over exactly the lags the middle
     owns plus the lags nobody owns.
  2. `middlePairs_card_le_middleCount_of_pos` and
     `middleCount_le_card_mul_middlePairs_card`: `q ≤ J_mid ≤ |S|·q`
     (left under the explicit hypothesis that every middle-touching
     pair is seen by ≥ 1 anchor), tying the unanchored middle count
     to the anchored count at the same scale `H = W`.
  3. `mechanism_assembly`: one master finite theorem packaging the
     middle identity, `J_mid ≤ B_strip ≤ B ≤ (W−|spent|)·|S|`,
     `J ≤ B_full`, `J ≤ |S|·W`, the weighted budget, the occupancy
     cap sum, the cluster floor, and `|unspent| = q + slack`, under
     explicit hypotheses.
  4. `mechanism_dichotomy`: simultaneous finite dichotomy — middle
     demands `(E,Q)` and anchored demand `D` pay their excesses as
     shortfall on the respective sides; a demand at/below the
     cluster floor provably cannot fire the anchored side.
  5. `isSidonDiff_image_ofNat`: the fc sum-form `IsSidon` on `ℕ`
     (from `Erdos30.lean`) transfers to the difference form on `ℤ`
     used by the finite mechanism, so admissible sets feed the
     mechanism with no normalization change.
  6. `FiniteExcessWitness` + `target_of_joint1_and_finite_excess`:
     IF Joint 1 holds (open hypothesis) AND profile-small sets
     uniformly supply a finite anchored demand exceeding the FULL
     budget `B` by `Δ` with `δ ≤ Δ/W` (open hypothesis, stated
     exactly), THEN the pinned Target follows, with the finite
     budget converting excess to normalized defect
     (`normalizedShortfall_ge`).  This is the exact composition;
     neither open hypothesis is proved or claimed here.

  DEFINITION CORRECTION (audit finding): the merged stack's
  `IsSidonDiff` second disjunct `(a = d ∧ b = c)` is unsatisfiable
  for `|A| ≥ 2`, making those statements vacuous as literally
  stated; corrected here to `(a = b ∧ c = d)` with no proof
  changes (all uses go through `owner_unique`) and non-vacuity
  witnesses `isSidonDiff_exA/exB`.  See the definition docstring.

  Locgap note (route killed, Dec 12): the slack split attributes
  `B − J_mid = unseen + locgap` exactly, but no quantization/lower
  bound on `locgap` is used or claimed anywhere below.  The excess
  witness in (6) must beat the whole budget `B` — unseen and locgap
  included — which is precisely why supplying it is the open gate
  (ML/OWN = JCO; container not dispensed).

  Labels: [Lean] everything proved below; [open] Joint 1 and the
  uniform finite excess; [exact-computation] `mechanism_check.py`
  (positive / falsifier / boundary controls, `-O`-safe).
-/
import Erdos30
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval

open Filter Topology

namespace SidonMechanism

/-! ## One set of definitions (PR #35/#36/#37/#39, unified) -/

/-- Sidon in difference form.  **Definition correction vs the
merged stack** (PR #35/#36/#37/#39): those files state the second
disjunct as `(a = d ∧ b = c)`, which makes the hypothesis
unsatisfiable for every `|A| ≥ 2` (take `a = b = x`, `c = d = y`,
`x ≠ y`: both differences are `0` but neither disjunct holds), so
the merged statements are vacuous as literally stated for
nontrivial `A`.  The correct second disjunct is `(a = b ∧ c = d)`
(both differences zero), equivalent to the sum form
`a + d = c + b → (a = c ∧ d = b) ∨ (a = b ∧ d = c)`.
Every proof below goes through `owner_unique`, whose second case
is still killed by positivity, so no proof changes.  Non-vacuity:
`isSidonDiff_exA`; correctness vs fc: `isSidonDiff_image_ofNat`. -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = b ∧ c = d)

/-- Positive differences realised inside `S`. -/
def posDiffs (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1

/-- Ordered pairs `x < y` inside `A`. -/
def pairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

/-- Short pairs of `A` at width `W`: `x < y`, `y - x ≤ W`. -/
def shortPairs (A : Finset ℤ) (W : ℕ) : Finset (ℤ × ℤ) :=
  (pairs A).filter fun p => p.2 - p.1 ≤ W

/-- Middle-touching short pairs: at least one endpoint in `M`. -/
def middlePairs (A M : Finset ℤ) (W : ℕ) : Finset (ℤ × ℤ) :=
  (shortPairs A W).filter fun p => p.1 ∈ M ∨ p.2 ∈ M

/-- Anchor multiplicity of a pair `{x, y}` (PR #36): how many anchored
windows `[s, s+W]`, `s ∈ S`, contain both points. -/
def anchorMultiplicity (S : Finset ℤ) (W : ℕ) (x y : ℤ) : ℕ :=
  (S.filter fun s => s ≤ x ∧ y ≤ s + W).card

/-- Middle-touching part of the anchored joint count `J`:
`J_mid = Σ_{middle-touching short pairs} μ_S(x,y)`.  By PR #36
`anchoredCount_eq_sum_pairs`, `J` is the same sum over all short
pairs, so this is exactly the middle-touching summand of `J`. -/
def middleCount (A S M : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ p ∈ middlePairs A M W, anchorMultiplicity S W p.1 p.2

/-- All-pairs version: `J` itself, in pair-multiplicity form. -/
def pairCount (A S : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ p ∈ shortPairs A W, anchorMultiplicity S W p.1 p.2

/-- Maximal anchor multiplicity at lag `d`:
`M_d = max_{s ∈ S} #{t ∈ S : s ≤ t ≤ s + W - d}`.
`μ_S(x, x+d)` counts anchors in `[x+d-W, x]`, an interval of length
`W-d`; sliding it right until its left endpoint hits an anchor does
not decrease the count, so this equals `max_x μ_S(x, x+d)`
(`anchorMultiplicity_le_maxMult`). -/
def maxMult (S : Finset ℤ) (W : ℕ) (d : ℤ) : ℕ :=
  S.sup fun s => (S.filter fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d).card

/-- Endpoint-spent short lags: lags owned by a pair inside `L` or
inside `R`, truncated to `[1, W]`. -/
def spentDiffs (L R : Finset ℤ) (W : ℕ) : Finset ℤ :=
  (posDiffs L ∪ posDiffs R) ∩ Finset.Icc 1 (W : ℤ)

/-- **Sharper anchored budget.**
`B = Σ_{d ∈ [1,W] \ spent} M_d`. -/
def sharpBudget (S L R : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W, maxMult S W d

/-- Full multiplicity budget (no spent exclusion):
`B_full = Σ_{d ∈ [1,W]} M_d`. -/
def fullBudget (S : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ d ∈ Finset.Icc 1 (W : ℤ), maxMult S W d

/-- Short positive differences of `S` at threshold `H`: `Δ⁺(S) ∩ [1, H]`. -/
def shortDiffs (S : Finset ℤ) (H : ℕ) : Finset ℤ :=
  (posDiffs S).filter fun u => u ≤ H

/-- Differences realised by middle-touching short pairs. -/
def middleDiffs (A M : Finset ℤ) (H : ℕ) : Finset ℤ :=
  (middlePairs A M H).image fun p => p.2 - p.1

/-- The anchored window `[s, s + W]` intersected with `A`. -/
def window (A : Finset ℤ) (s : ℤ) (W : ℕ) : Finset ℤ :=
  A.filter fun x => s ≤ x ∧ x ≤ s + W

/-- Anchored joint count `J(A, S, W) = Σ_{s ∈ S} C(|A ∩ [s, s+W]|, 2)`. -/
def anchoredCount (A S : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ s ∈ S, (window A s W).card.choose 2

/-- Endpoint-determined anchor set: left cluster points anchor windows
to the right, right cluster points anchor windows ending at them. -/
def anchorsOf (L R : Finset ℤ) (W : ℕ) : Finset ℤ :=
  L ∪ R.image fun r => r - W

/-- Lag multiset of `A`: all positive differences with multiplicity.
Every translation-invariant test of lag counts factors through this. -/
def lagMultiset (A : Finset ℤ) : Multiset ℤ :=
  (pairs A).val.map fun p => p.2 - p.1

/-! ## Finite core: owner uniqueness and capacities -/

theorem mem_posDiffs {S : Finset ℤ} {u : ℤ} :
    u ∈ posDiffs S ↔ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y - x = u := by
  constructor
  · intro hu
    rw [posDiffs, Finset.mem_image] at hu
    obtain ⟨p, hp, hpu⟩ := hu
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, hpu⟩
  · rintro ⟨x, hx, y, hy, hlt, rfl⟩
    rw [posDiffs, Finset.mem_image]
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩, rfl⟩

/-- Owner uniqueness: a positive difference has at most one owner pair
(PR #36 / PR #30). -/
theorem owner_unique {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (h : y - x = y' - x') (hpos : 0 < y - x) :
    x = x' ∧ y = y' := by
  rcases hA y hy x hx y' hy' x' hx' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2, h1⟩
  · omega

/-- Membership unpacking for middle-touching short pairs. -/
theorem mem_middlePairs {A M : Finset ℤ} {W : ℕ} {p : ℤ × ℤ} :
    p ∈ middlePairs A M W ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ W ∧
        (p.1 ∈ M ∨ p.2 ∈ M) := by
  simp [middlePairs, shortPairs, pairs, and_assoc]

/-- Membership unpacking for short pairs. -/
theorem mem_shortPairs {A : Finset ℤ} {W : ℕ} {p : ℤ × ℤ} :
    p ∈ shortPairs A W ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2 - p.1 ≤ W := by
  simp [shortPairs, pairs, and_assoc]

/-- Exact internal capacity `|Δ⁺(S)| = C(|S|, 2)` (adapted from PR #24). -/
theorem card_posDiffs_eq_choose {S : Finset ℤ} (hS : IsSidonDiff S) :
    (posDiffs S).card = S.card.choose 2 := by
  rw [posDiffs, Finset.card_image_of_injOn]
  · exact Finset.card_product_filter_lt
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    have h := owner_unique hS hp.1.1 hp.1.2 hq.1.1 hq.1.2 hpq (by omega)
    exact Prod.ext h.1 h.2

theorem sidon_subset {A S : Finset ℤ} (hA : IsSidonDiff A) (hS : S ⊆ A) :
    IsSidonDiff S :=
  fun a ha b hb c hc d hd h =>
    hA a (hS ha) b (hS hb) c (hS hc) d (hS hd) h

/-- Difference sets of disjoint subclusters of a Sidon set are disjoint:
each positive distance is spendable once (adapted from PR #24). -/
theorem posDiffs_disjoint_of_disjoint {A S₁ S₂ : Finset ℤ}
    (hA : IsSidonDiff A) (h₁ : S₁ ⊆ A) (h₂ : S₂ ⊆ A)
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (posDiffs S₁) (posDiffs S₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_posDiffs] at hu₁ hu₂
  obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu₁
  obtain ⟨x', hx', y', hy', hlt', hu_eq'⟩ := hu₂
  have h := owner_unique hA (h₁ hx) (h₁ hy) (h₂ hx') (h₂ hy')
    (by omega) (by omega)
  have hmem : x ∈ S₁ ∩ S₂ :=
    Finset.mem_inter.mpr ⟨hx, h.1 ▸ hx'⟩
  rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
  rw [hdisj] at hmem
  exact Finset.notMem_empty x hmem

/-- Middle-touching short pairs have distinct differences: the middle
cannot spend the same short distance twice. -/
theorem card_middleDiffs_eq {A M : Finset ℤ} {H : ℕ} (hA : IsSidonDiff A) :
    (middleDiffs A M H).card = (middlePairs A M H).card := by
  rw [middleDiffs, Finset.card_image_of_injOn]
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_middlePairs] at hp hq
  have h := owner_unique hA hp.1 hp.2.1 hq.1 hq.2.1 hpq (by omega)
  exact Prod.ext h.1 h.2

/-- A middle-touching short difference is disjoint from endpoint-internal
short differences when the middle is disjoint from that endpoint:
the endpoints' spend cannot be re-spent by the middle. -/
theorem disjoint_shortDiffs_middleDiffs {A S M : Finset ℤ} {H : ℕ}
    (hA : IsSidonDiff A) (hS : S ⊆ A) (_hM : M ⊆ A)
    (hdisj : Disjoint S M) :
    Disjoint (shortDiffs S H) (middleDiffs A M H) := by
  rw [Finset.disjoint_left]
  intro u huS huM
  rw [shortDiffs, Finset.mem_filter, mem_posDiffs] at huS
  obtain ⟨⟨x, hx, y, hy, hlt, hu_eq⟩, _⟩ := huS
  rw [middleDiffs, Finset.mem_image] at huM
  obtain ⟨p, hp, hpu⟩ := huM
  obtain ⟨hp1, hp2, _hplt, _hpshort, hptouch⟩ := mem_middlePairs.mp hp
  have h := owner_unique hA (hS hx) (hS hy) hp1 hp2
    (by omega) (by omega)
  -- The owner pair is simultaneously inside `S` and touching `M`.
  rcases hptouch with hpM | hpM
  · have hmem : x ∈ S ∩ M :=
      Finset.mem_inter.mpr ⟨hx, h.1 ▸ hpM⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at hmem
    exact Finset.notMem_empty x hmem
  · have hmem : y ∈ S ∩ M :=
      Finset.mem_inter.mpr ⟨hy, h.2 ▸ hpM⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at hmem
    exact Finset.notMem_empty y hmem

theorem shortDiffs_subset_Icc {S : Finset ℤ} {H : ℕ} :
    shortDiffs S H ⊆ Finset.Icc (1 : ℤ) (H : ℤ) := by
  intro u hu
  rw [shortDiffs, Finset.mem_filter, mem_posDiffs] at hu
  obtain ⟨⟨x, _, y, _, hlt, hu_eq⟩, huH⟩ := hu
  rw [Finset.mem_Icc]
  omega

theorem middleDiffs_subset_Icc {A M : Finset ℤ} {H : ℕ} :
    middleDiffs A M H ⊆ Finset.Icc (1 : ℤ) (H : ℤ) := by
  intro u hu
  rw [middleDiffs, Finset.mem_image] at hu
  obtain ⟨p, hp, hpu⟩ := hu
  obtain ⟨_hp1, _hp2, hplt, hpshort, _hptouch⟩ := mem_middlePairs.mp hp
  rw [Finset.mem_Icc]
  omega

/-- **Multiplicity cap.** Every pair's anchor multiplicity is at most
the maximal multiplicity at its lag: `μ_S(x,y) ≤ M_{y-x}`.
The anchors counted by `μ` lie in `[y-W, x]`; taking `s₀` the least
of them, they all lie in `[s₀, s₀ + W - (y-x)]`. -/
theorem anchorMultiplicity_le_maxMult (S : Finset ℤ) (W : ℕ) (x y : ℤ) :
    anchorMultiplicity S W x y ≤ maxMult S W (y - x) := by
  rw [anchorMultiplicity]
  by_cases hempty : (S.filter fun s => s ≤ x ∧ y ≤ s + W) = ∅
  · rw [hempty]; exact Nat.zero_le _
  · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_of_ne_empty hempty
    -- use the least counted anchor as the interval's left endpoint
    set T := S.filter (fun s => s ≤ x ∧ y ≤ s + W) with hT
    have hne : T.Nonempty := ⟨s₀, hs₀⟩
    have hmin_mem : T.min' hne ∈ T := Finset.min'_mem T hne
    have hmin_props : T.min' hne ∈ S ∧ T.min' hne ≤ x ∧
        y ≤ T.min' hne + W := Finset.mem_filter.mp hmin_mem
    have hsub : T ⊆ S.filter
        (fun t => T.min' hne ≤ t ∧ t ≤ T.min' hne + (W : ℤ) - (y - x)) := by
      intro t ht
      have htT := ht
      rw [hT, Finset.mem_filter] at ht
      rw [Finset.mem_filter]
      refine ⟨ht.1, Finset.min'_le T t htT, ?_⟩
      have hmin_le : y - (W : ℤ) ≤ T.min' hne := by omega
      omega
    calc T.card
        ≤ (S.filter
            (fun t => T.min' hne ≤ t ∧
              t ≤ T.min' hne + (W : ℤ) - (y - x))).card :=
          Finset.card_le_card hsub
      _ ≤ maxMult S W (y - x) :=
          Finset.le_sup (f := fun s => (S.filter fun t => s ≤ t ∧
                t ≤ s + (W : ℤ) - (y - x)).card) hmin_props.1

/-- `M_d ≤ |S|`: the per-lag cap never exceeds the naive per-window
count. -/
theorem maxMult_le_card (S : Finset ℤ) (W : ℕ) (d : ℤ) :
    maxMult S W d ≤ S.card := by
  apply Finset.sup_le
  intro s _
  exact Finset.card_filter_le _ _

/-- `M_d` is antitone in the lag: longer lags fit in fewer anchored
windows. -/
theorem maxMult_antitone (S : Finset ℤ) (W : ℕ) {d₁ d₂ : ℤ}
    (h : d₁ ≤ d₂) : maxMult S W d₂ ≤ maxMult S W d₁ := by
  unfold maxMult
  apply Finset.sup_le
  intro s hs
  refine le_trans (Finset.card_le_card ?_)
    (Finset.le_sup (f := fun s => (S.filter fun t => s ≤ t ∧
      t ≤ s + (W : ℤ) - d₁).card) hs)
  intro t ht
  rw [Finset.mem_filter] at ht ⊢
  exact ⟨ht.1, ht.2.1, by omega⟩

/-- A cluster of anchors of diameter `≤ W - d` forces `M_d` to be at
least the cluster size.  This is why endpoint-point anchors cannot
make the budget small: `M_d ≥ max(|L|, |R|)` at every lag
`d ≤ W - diam`, spent or not (see `SHARPER-BUDGET.md`). -/
theorem cluster_le_maxMult {S C : Finset ℤ} (hC : C ⊆ S)
    (hne : C.Nonempty) {W : ℕ} {d : ℤ}
    (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ (W : ℤ) - d) :
    C.card ≤ maxMult S W d := by
  have hmin_mem : C.min' hne ∈ C := Finset.min'_mem C hne
  have hsub : C ⊆ S.filter
      (fun t => C.min' hne ≤ t ∧ t ≤ C.min' hne + (W : ℤ) - d) := by
    intro t ht
    rw [Finset.mem_filter]
    exact ⟨hC ht, Finset.min'_le C t ht, by
      have := hdiam (C.min' hne) hmin_mem t ht; omega⟩
  exact le_trans (Finset.card_le_card hsub)
    (Finset.le_sup (f := fun s => (S.filter fun t => s ≤ t ∧
      t ≤ s + (W : ℤ) - d).card) (hC hmin_mem))

/-- Lag map is injective on short pairs of a Sidon set (owner
uniqueness). -/
theorem lag_injOn_shortPairs {A : Finset ℤ} (hA : IsSidonDiff A) (W : ℕ) :
    Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1) (shortPairs A W) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_shortPairs] at hp hq
  have h := owner_unique hA hp.1 hp.2.1 hq.1 hq.2.1 hpq (by omega)
  exact Prod.ext h.1 h.2

/-- Lags owned by middle-touching short pairs avoid the spent set:
an endpoint-internal owner of the same lag would, by owner
uniqueness, be the same pair, contradicting disjointness. -/
theorem lag_mem_of_middle {A L R M : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M)
    {W : ℕ} {p : ℤ × ℤ} (hp : p ∈ middlePairs A M W) :
    p.2 - p.1 ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W := by
  rw [mem_middlePairs] at hp
  obtain ⟨hxA, hyA, hlt, hshort, htouch⟩ := hp
  rw [Finset.mem_sdiff]
  constructor
  · rw [Finset.mem_Icc]; omega
  · intro hspent
    rw [spentDiffs, Finset.mem_inter, Finset.mem_union] at hspent
    rcases hspent.1 with h | h <;>
      rw [mem_posDiffs] at h <;>
      obtain ⟨x', hx', y', hy', hlt', hlag⟩ := h
    · have hown := owner_unique hA hxA hyA (hL hx') (hL hy')
        hlag.symm (by omega)
      rcases htouch with hm | hm
      · exact Finset.disjoint_left.mp hLM (hown.1 ▸ hx') hm
      · exact Finset.disjoint_left.mp hLM (hown.2 ▸ hy') hm
    · have hown := owner_unique hA hxA hyA (hR hx') (hR hy')
        hlag.symm (by omega)
      rcases htouch with hm | hm
      · exact Finset.disjoint_left.mp hRM (hown.1 ▸ hx') hm
      · exact Finset.disjoint_left.mp hRM (hown.2 ▸ hy') hm

/-! ## Anchored window count `J` (PR #36) -/

/-- One anchored window spends at most `W` lags: `C(|A ∩ [s, s+W]|, 2) ≤ W`. -/
theorem window_choose_le {A : Finset ℤ} (hA : IsSidonDiff A) (s : ℤ) (W : ℕ) :
    (window A s W).card.choose 2 ≤ W := by
  have hsub : posDiffs (window A s W) ⊆ Finset.Icc (1 : ℤ) (W : ℤ) := by
    intro u hu
    rw [mem_posDiffs] at hu
    obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu
    rw [window, Finset.mem_filter] at hx hy
    rw [Finset.mem_Icc]
    omega
  have hle := Finset.card_le_card hsub
  have hIcc : (Finset.Icc (1 : ℤ) (W : ℤ)).card = W := by simp
  have hcard : (posDiffs (window A s W)).card
      = (window A s W).card.choose 2 :=
    card_posDiffs_eq_choose
      (sidon_subset hA (Finset.filter_subset _ _))
  omega

/-- **Anchored budget.** `J(A, S, W) ≤ |S| · W` for Sidon `A`. -/
theorem anchoredCount_le {A S : Finset ℤ} (hA : IsSidonDiff A) (W : ℕ) :
    anchoredCount A S W ≤ S.card * W := by
  rw [anchoredCount]
  calc ∑ s ∈ S, (window A s W).card.choose 2
      ≤ ∑ _s ∈ S, W :=
        Finset.sum_le_sum fun s _ => window_choose_le hA s W
    _ = S.card * W := by simp

/-- Pairs inside one anchored window, as a filter of all pairs of `A`. -/
theorem pairs_window_eq_filter (A : Finset ℤ) (s : ℤ) (W : ℕ) :
    pairs (window A s W)
      = (pairs A).filter (fun p => s ≤ p.1 ∧ p.2 ≤ s + W) := by
  ext p
  simp only [pairs, window, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨⟨hxA, hsx, _⟩, hyA, _, hys⟩, hlt⟩
    exact ⟨⟨⟨hxA, hyA⟩, hlt⟩, hsx, hys⟩
  · rintro ⟨⟨⟨hxA, hyA⟩, hlt⟩, hsx, hys⟩
    exact ⟨⟨⟨hxA, hsx, by omega⟩, hyA, by omega, hys⟩, hlt⟩

/-- **Pair-multiplicity identity.** The anchored joint count is the sum
over short pairs of their anchor multiplicity.  Location enters through
`μ_S(x, y) = #{s ∈ S : s ≤ x ∧ y ≤ s + W}`; a formal middle that only
specifies lag counts does not determine this sum. -/
theorem anchoredCount_eq_sum_pairs (A S : Finset ℤ) (W : ℕ) :
    anchoredCount A S W
      = ∑ p ∈ shortPairs A W, anchorMultiplicity S W p.1 p.2 := by
  have hchoose : ∀ s : ℤ, (window A s W).card.choose 2
      = ((pairs A).filter (fun p => s ≤ p.1 ∧ p.2 ≤ s + W)).card := by
    intro s
    rw [← pairs_window_eq_filter, pairs, Finset.card_product_filter_lt]
  calc anchoredCount A S W
      = ∑ s ∈ S, ((pairs A).filter
          (fun p => s ≤ p.1 ∧ p.2 ≤ s + W)).card :=
        Finset.sum_congr rfl (fun s _ => hchoose s)
    _ = ∑ s ∈ S, ∑ p ∈ pairs A,
          (if s ≤ p.1 ∧ p.2 ≤ s + W then 1 else 0) :=
        Finset.sum_congr rfl (fun s _ => (Finset.sum_boole _ _).symm)
    _ = ∑ p ∈ pairs A, ∑ s ∈ S,
          (if s ≤ p.1 ∧ p.2 ≤ s + W then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ shortPairs A W, anchorMultiplicity S W p.1 p.2 := by
        rw [shortPairs, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        rw [pairs, Finset.mem_filter, Finset.mem_product] at hp
        split_ifs with hshort
        · rw [anchorMultiplicity]
          exact_mod_cast Finset.sum_boole _ _
        · apply Finset.sum_eq_zero
          intro s _
          split_ifs with hs
          · exact absurd (by omega : p.2 - p.1 ≤ (W : ℤ)) hshort
          · rfl

/-- **Finite anchored dichotomy (conditional on profile demands).**
If anchored-window occupancy demands `m s` exceed the anchored budget
in capacity, `Σ C(m s, 2) > |S| · W`, then some anchored window falls
short of its demand.  Supplying demands with excess from the forced
endpoint+middle profile is the open Joint-2 content; no excess is
claimed here. -/
theorem exists_window_lt_of_demand_gt {A S : Finset ℤ} (hA : IsSidonDiff A)
    (W : ℕ) (m : ℤ → ℕ)
    (hdemand : S.card * W < ∑ s ∈ S, (m s).choose 2) :
    ∃ s ∈ S, (window A s W).card < m s := by
  by_contra hcon
  simp only [not_exists, not_and, not_lt] at hcon
  have hle : ∑ s ∈ S, (m s).choose 2 ≤ anchoredCount A S W :=
    Finset.sum_le_sum fun s hs =>
      Nat.choose_le_choose 2 (hcon s hs)
  have hbudget := anchoredCount_le hA (S := S) W
  omega

/-- Homometric witness, left: Sidon, lags `{1,…,13,16,17}` each once. -/
def exA : Finset ℤ := {0, 1, 4, 10, 12, 17}

/-- Homometric witness, right: same lag multiset, different locations. -/
def exB : Finset ℤ := {0, 1, 8, 11, 13, 17}

theorem lagMultiset_exA_eq_exB : lagMultiset exA = lagMultiset exB := by
  decide

theorem anchoredCount_exA : anchoredCount exA {0, 13} 4 = 3 := by
  decide

theorem anchoredCount_exB : anchoredCount exB {0, 13} 4 = 2 := by
  decide

/-- **Lag counts cannot see the anchored joint count.**  No function of
the lag multiset computes `J(·, {0, 13}, 4)`: the homometric pair has
identical lag multisets and anchored counts `3 ≠ 2`.  In particular
every translation-invariant quadratic test of lag counts — a function
of the lag multiset — is blind to the anchored count.  This is the
finite mechanism behind the formal-middle relaxation counterexample:
location and shared points are exactly what lag data drops. -/
theorem lagMultiset_not_determine_anchoredCount :
    ¬ ∃ F : Multiset ℤ → ℕ,
      ∀ A : Finset ℤ, anchoredCount A {0, 13} 4 = F (lagMultiset A) := by
  rintro ⟨F, hF⟩
  have h1 := hF exA
  have h2 := hF exB
  rw [anchoredCount_exA, lagMultiset_exA_eq_exB] at h1
  rw [anchoredCount_exB] at h2
  omega

/-! ## Sharper anchored budget `J_mid ≤ B` (PR #37) -/

/-- **Sharper anchored budget (main).**
`J_mid ≤ Σ_{d ∈ [1,W] \ spent} M_d` for Sidon `A` and pairwise
endpoint/middle-disjoint `L, R, M` with `L, R ⊆ A`.  Each
middle-touching short pair owns a distinct unspent lag and
contributes at most that lag's maximal multiplicity. -/
theorem middleCount_le_sharpBudget {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ) :
    middleCount A S M W ≤ sharpBudget S L R W := by
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1)
      (middlePairs A M W) :=
    (lag_injOn_shortPairs hA W).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have himage : (middlePairs A M W).image (fun p => p.2 - p.1)
      ⊆ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact lag_mem_of_middle hA hL hR hLM hRM hp
  calc middleCount A S M W
      ≤ ∑ p ∈ middlePairs A M W, maxMult S W (p.2 - p.1) :=
        Finset.sum_le_sum fun p _ =>
          anchorMultiplicity_le_maxMult S W p.1 p.2
    _ = ∑ d ∈ (middlePairs A M W).image (fun p => p.2 - p.1),
          maxMult S W d :=
        (Finset.sum_image hinj).symm
    _ ≤ sharpBudget S L R W :=
        Finset.sum_le_sum_of_subset himage

/-- **Exact slack decomposition.** The budget exceeds `J_mid` by
exactly two nonnegative terms: maximal multiplicities of unspent
lags that no middle-touching pair owns (unseen lags), plus, per
middle-touching pair, the gap between its lag's maximal multiplicity
and its actual multiplicity (location gap).  Computation
(`sharp_check.py`) attributes the looseness at endpoint anchors
overwhelmingly to unseen lags. -/
theorem sharpBudget_eq_middleCount_add_slack {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ) :
    sharpBudget S L R W = middleCount A S M W
      + ∑ d ∈ (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W)
            \ (middlePairs A M W).image (fun p => p.2 - p.1),
          maxMult S W d
      + ∑ p ∈ middlePairs A M W,
          (maxMult S W (p.2 - p.1) - anchorMultiplicity S W p.1 p.2) := by
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1)
      (middlePairs A M W) :=
    (lag_injOn_shortPairs hA W).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have himage : (middlePairs A M W).image (fun p => p.2 - p.1)
      ⊆ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact lag_mem_of_middle hA hL hR hLM hRM hp
  have hsplit := Finset.sum_sdiff (f := maxMult S W) himage
  have himg : ∑ d ∈ (middlePairs A M W).image (fun p => p.2 - p.1),
        maxMult S W d
      = ∑ p ∈ middlePairs A M W, maxMult S W (p.2 - p.1) :=
    Finset.sum_image hinj
  have hpair : ∑ p ∈ middlePairs A M W, maxMult S W (p.2 - p.1)
      = middleCount A S M W
        + ∑ p ∈ middlePairs A M W,
            (maxMult S W (p.2 - p.1)
              - anchorMultiplicity S W p.1 p.2) := by
    rw [middleCount, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    exact (Nat.add_sub_cancel'
      (anchorMultiplicity_le_maxMult S W p.1 p.2)).symm
  rw [sharpBudget]
  omega

/-- Full budget: `J ≤ Σ_{d ∈ [1,W]} M_d` (pair form of `J`, PR #36
identity), with no spent exclusion needed. -/
theorem pairCount_le_fullBudget {A S : Finset ℤ} (hA : IsSidonDiff A)
    (W : ℕ) : pairCount A S W ≤ fullBudget S W := by
  have himage : (shortPairs A W).image (fun p => p.2 - p.1)
      ⊆ Finset.Icc 1 (W : ℤ) := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    rw [mem_shortPairs] at hp
    rw [Finset.mem_Icc]; omega
  calc pairCount A S W
      ≤ ∑ p ∈ shortPairs A W, maxMult S W (p.2 - p.1) :=
        Finset.sum_le_sum fun p _ =>
          anchorMultiplicity_le_maxMult S W p.1 p.2
    _ = ∑ d ∈ (shortPairs A W).image (fun p => p.2 - p.1),
          maxMult S W d :=
        (Finset.sum_image (lag_injOn_shortPairs hA W)).symm
    _ ≤ fullBudget S W := Finset.sum_le_sum_of_subset himage

/-- The sharper budget beats the naive `|S|·W` budget of PR #36 by
at least the spent-lag factor: `B ≤ (W - |spent|)·|S| ≤ W·|S|`,
and typically by much more since `M_d ≪ |S|` at most lags
(computation, `SHARPER-BUDGET.md`). -/
theorem sharpBudget_le {S L R : Finset ℤ} (W : ℕ) :
    sharpBudget S L R W ≤ (W - (spentDiffs L R W).card) * S.card := by
  have hspent_sub : spentDiffs L R W ⊆ Finset.Icc 1 (W : ℤ) :=
    Finset.inter_subset_right
  have hcard : (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card
      = W - (spentDiffs L R W).card := by
    rw [Finset.card_sdiff_of_subset hspent_sub]
    simp
  calc sharpBudget S L R W
      ≤ ∑ _d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W, S.card :=
        Finset.sum_le_sum fun d _ => maxMult_le_card S W d
    _ = (W - (spentDiffs L R W).card) * S.card := by
        simp [Finset.sum_const, hcard]

/-- **Finite demand dichotomy (conditional on Joint-1 demand).**
If a profile argument demands `J_mid ≥ D` with `D` exceeding the
sharper budget, the demand fails by at least the excess:
`D - J_mid ≥ D - B`.  Supplying such a `D` from the forced
endpoint+middle profile (Joint 1) is the open Joint-2 content;
no excess is claimed here, and computation shows `D` would have to
beat the actual `J_mid` of near-extremal families by a large factor
at endpoint anchors (`SHARPER-BUDGET.md`). -/
theorem anchored_shortfall_ge_excess {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W D : ℕ) :
    D - sharpBudget S L R W ≤ D - middleCount A S M W := by
  have h := middleCount_le_sharpBudget (S := S) hA hL hR hLM hRM W
  omega

/-! ## Middle spend-once budget (PR #35) -/

/-- **Middle budget (spend-once).**  Endpoint-internal short spend plus
middle-touching short pairs is at most the number `H` of short
distances available. -/
theorem middle_budget_le {A L R M : Finset ℤ} {H : ℕ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A) (hM : M ⊆ A)
    (hLR : Disjoint L R) (hLM : Disjoint L M) (hRM : Disjoint R M) :
    (shortDiffs L H).card + (shortDiffs R H).card
      + (middlePairs A M H).card ≤ H := by
  have hdisjLR : Disjoint (shortDiffs L H) (shortDiffs R H) := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact (Finset.disjoint_left.mp
      (posDiffs_disjoint_of_disjoint hA hL hR hLR))
      (Finset.mem_filter.mp huL).1 (Finset.mem_filter.mp huR).1
  have hdisjLM : Disjoint (shortDiffs L H) (middleDiffs A M H) :=
    disjoint_shortDiffs_middleDiffs hA hL hM hLM
  have hdisjRM : Disjoint (shortDiffs R H) (middleDiffs A M H) :=
    disjoint_shortDiffs_middleDiffs hA hR hM hRM
  have hunion : shortDiffs L H ∪ shortDiffs R H ∪ middleDiffs A M H
      ⊆ Finset.Icc (1 : ℤ) (H : ℤ) := by
    apply Finset.union_subset (Finset.union_subset
      shortDiffs_subset_Icc shortDiffs_subset_Icc) middleDiffs_subset_Icc
  have hcard : (shortDiffs L H ∪ shortDiffs R H ∪ middleDiffs A M H).card
      = (shortDiffs L H).card + (shortDiffs R H).card
        + (middleDiffs A M H).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisjLR]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjLM, hdisjRM⟩
  have hle := Finset.card_le_card hunion
  rw [hcard, card_middleDiffs_eq hA] at hle
  have hIcc : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by simp
  omega

/-- **Exact budget identity.**  Endpoint spend + middle pairs + slack
`= H`, where slack counts exactly the short distances spent by neither
(missing lags, plus any `L`–`R` cross lags `≤ H`).  Nothing is lost:
saturation (`slack = 0`) is equivalent to every short distance being
spent by an endpoint-internal or middle-touching pair. -/
theorem middle_budget_eq_add_slack {A L R M : Finset ℤ} {H : ℕ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A) (hM : M ⊆ A)
    (hLR : Disjoint L R) (hLM : Disjoint L M) (hRM : Disjoint R M) :
    (shortDiffs L H).card + (shortDiffs R H).card
        + (middlePairs A M H).card
        + (Finset.Icc (1 : ℤ) (H : ℤ) \
            (shortDiffs L H ∪ shortDiffs R H ∪ middleDiffs A M H)).card
      = H := by
  have hdisjLR : Disjoint (shortDiffs L H) (shortDiffs R H) := by
    rw [Finset.disjoint_left]
    intro u huL huR
    exact (Finset.disjoint_left.mp
      (posDiffs_disjoint_of_disjoint hA hL hR hLR))
      (Finset.mem_filter.mp huL).1 (Finset.mem_filter.mp huR).1
  have hdisjLM : Disjoint (shortDiffs L H) (middleDiffs A M H) :=
    disjoint_shortDiffs_middleDiffs hA hL hM hLM
  have hdisjRM : Disjoint (shortDiffs R H) (middleDiffs A M H) :=
    disjoint_shortDiffs_middleDiffs hA hR hM hRM
  have hunion : shortDiffs L H ∪ shortDiffs R H ∪ middleDiffs A M H
      ⊆ Finset.Icc (1 : ℤ) (H : ℤ) :=
    Finset.union_subset (Finset.union_subset
      shortDiffs_subset_Icc shortDiffs_subset_Icc) middleDiffs_subset_Icc
  have hcard : (shortDiffs L H ∪ shortDiffs R H ∪ middleDiffs A M H).card
      = (shortDiffs L H).card + (shortDiffs R H).card
        + (middleDiffs A M H).card := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint hdisjLR]
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjLM, hdisjRM⟩
  have hsdiff := Finset.card_sdiff_of_subset hunion
  have hIcc : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by simp
  have hle := Finset.card_le_card hunion
  rw [hcard, card_middleDiffs_eq hA, hIcc] at hle
  rw [hcard, card_middleDiffs_eq hA] at hsdiff
  omega

/-- **Finite Joint-2 dichotomy (conditional on profile demands).**
If endpoint demand `E` plus middle demand `Q` exceeds the short-distance
budget `H` by `Δ`, then endpoint shortfall plus middle shortfall is at
least `Δ`: both demands cannot saturate simultaneously, and the excess
is paid on at least one side.  Supplying demands with `Δ ≥ δ·H`,
`δ > 0` fixed, from the forced profile is the open Joint-2 content;
no `δ` is claimed here. -/
theorem middle_shortfall_ge_excess {A L R M : Finset ℤ} {H : ℕ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A) (hM : M ⊆ A)
    (hLR : Disjoint L R) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (E Q Δ : ℤ) (hdemand : (H : ℤ) + Δ ≤ E + Q) :
    Δ ≤ (E - ((shortDiffs L H).card + (shortDiffs R H).card : ℕ))
        + (Q - (middlePairs A M H).card) := by
  have hbudget : (shortDiffs L H).card + (shortDiffs R H).card
      + (middlePairs A M H).card ≤ H :=
    middle_budget_le hA hL hR hM hLR hLM hRM
  omega

/-- **Block budget / width pricing.**  Pairwise disjoint subclusters of
a Sidon set, each of diameter `≤ H`, spend disjoint short distances, so
their exact internal capacities sum to at most `H`:
`Σᵢ C(|Sᵢ|, 2) ≤ H`.  With endpoint clusters and middle windows as the
blocks, this is the middle budget in window form. -/
theorem sum_choose_le_of_diam_le {A : Finset ℤ} {ι : Type*}
    (hA : IsSidonDiff A) (s : Finset ι) (S : ι → Finset ℤ) {H : ℕ}
    (hsub : ∀ i ∈ s, S i ⊆ A)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hdiam : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, y - x ≤ H) :
    ∑ i ∈ s, (S i).card.choose 2 ≤ H := by
  have hdiffs_sub : ∀ i ∈ s, posDiffs (S i) ⊆ Finset.Icc (1 : ℤ) (H : ℤ) := by
    intro i hi u hu
    rw [mem_posDiffs] at hu
    obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu
    rw [Finset.mem_Icc]
    have := hdiam i hi x hx y hy
    omega
  have hunion : s.biUnion (fun i => posDiffs (S i)) ⊆ Finset.Icc (1 : ℤ) (H : ℤ) :=
    Finset.biUnion_subset.mpr hdiffs_sub
  have hcard : (s.biUnion (fun i => posDiffs (S i))).card
      = ∑ i ∈ s, (posDiffs (S i)).card :=
    Finset.card_biUnion (fun i hi j hj hij =>
      posDiffs_disjoint_of_disjoint hA (hsub i hi) (hsub j hj)
        (hdisj i hi j hj hij))
  have hle := Finset.card_le_card hunion
  rw [hcard] at hle
  have hIcc : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by simp
  have hsum : ∑ i ∈ s, (posDiffs (S i)).card
      = ∑ i ∈ s, (S i).card.choose 2 :=
    Finset.sum_congr rfl (fun i hi =>
      card_posDiffs_eq_choose (sidon_subset hA (hsub i hi)))
  omega

theorem sq_eq_two_mul_choose_add (n : ℕ) :
    n ^ 2 = 2 * n.choose 2 + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith [ih]

/-- **Width-priced partition.**  An `m`-point Sidon cluster partitioned
into `K` pairwise disjoint subclusters of diameter `≤ H` (sizes summing
to `m`) satisfies `m² ≤ K·(2H + m)`: at scale `H` at least
`m²/(2H + m)` windows are needed.  This prices width for scale
selection; it is not the C-ALIGN prefix/shell deficit (PR #24/#29),
whose cross-term form remains open. -/
theorem width_priced_partition {A : Finset ℤ} {ι : Type*}
    (hA : IsSidonDiff A) (s : Finset ι) (S : ι → Finset ℤ) {H m : ℕ}
    (hsub : ∀ i ∈ s, S i ⊆ A)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j))
    (hdiam : ∀ i ∈ s, ∀ x ∈ S i, ∀ y ∈ S i, y - x ≤ H)
    (hsum : ∑ i ∈ s, (S i).card = m) :
    m ^ 2 ≤ s.card * (2 * H + m) := by
  have hbudget := sum_choose_le_of_diam_le hA s S hsub hdisj hdiam
  -- Σ nᵢ² = 2·Σ C(nᵢ,2) + m ≤ 2H + m.
  have hsq : ∑ i ∈ s, (S i).card ^ 2 ≤ 2 * H + m := by
    have h1 : ∑ i ∈ s, (S i).card ^ 2
        = 2 * (∑ i ∈ s, (S i).card.choose 2) + m := by
      rw [← hsum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => sq_eq_two_mul_choose_add _)
    omega
  -- Cauchy: m² = (Σ nᵢ)² ≤ K · Σ nᵢ².
  have hcauchy : (∑ i ∈ s, (S i).card) ^ 2
      ≤ s.card * ∑ i ∈ s, (S i).card ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun _ => (1 : ℕ)) (fun i => (S i).card)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      at h
    exact h
  rw [hsum] at hcauchy
  exact le_trans hcauchy (Nat.mul_le_mul_left _ hsq)

/-! ## Threshold budget: master cap, strip, weighted, occupancy, floor (PR #39) -/

/-- **Master cap budget.** For any pair statistic `f` and per-lag cap
`cap` with `f p ≤ cap (lag p)` on middle-touching short pairs,
`Σ f ≤ Σ_{d ∈ [1,W] \ spent} cap d`. -/
theorem middleSum_le_capBudget {A L R M : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ)
    (f : ℤ × ℤ → ℕ) (cap : ℤ → ℕ)
    (hcap : ∀ p ∈ middlePairs A M W, f p ≤ cap (p.2 - p.1)) :
    ∑ p ∈ middlePairs A M W, f p
      ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W, cap d := by
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1)
      (middlePairs A M W) :=
    (lag_injOn_shortPairs hA W).mono
      (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have himage : (middlePairs A M W).image (fun p => p.2 - p.1)
      ⊆ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W := by
    intro d hd
    rw [Finset.mem_image] at hd
    obtain ⟨p, hp, rfl⟩ := hd
    exact lag_mem_of_middle hA hL hR hLM hRM hp
  calc ∑ p ∈ middlePairs A M W, f p
      ≤ ∑ p ∈ middlePairs A M W, cap (p.2 - p.1) :=
        Finset.sum_le_sum hcap
    _ = ∑ d ∈ (middlePairs A M W).image (fun p => p.2 - p.1), cap d :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W, cap d :=
        Finset.sum_le_sum_of_subset himage

/-- Location-restricted maximal multiplicity: owner location `x`
restricted to the strip `[lo, hi]`. -/
def stripMaxMult (S : Finset ℤ) (W : ℕ) (lo hi d : ℤ) : ℕ :=
  (Finset.Icc lo hi).sup fun x => anchorMultiplicity S W x (x + d)

theorem anchorMultiplicity_le_stripMaxMult {S : Finset ℤ} {W : ℕ}
    {lo hi x d : ℤ} (hx : x ∈ Finset.Icc lo hi) :
    anchorMultiplicity S W x (x + d) ≤ stripMaxMult S W lo hi d := by
  unfold stripMaxMult
  exact Finset.le_sup (f := fun x => anchorMultiplicity S W x (x + d)) hx

/-- Strip cap never exceeds the unrestricted cap `M_d`. -/
theorem stripMaxMult_le_maxMult (S : Finset ℤ) (W : ℕ) (lo hi d : ℤ) :
    stripMaxMult S W lo hi d ≤ maxMult S W d := by
  apply Finset.sup_le
  intro x _
  have h := anchorMultiplicity_le_maxMult S W x (x + d)
  simpa using h

/-- **Strip budget.** If every middle-touching pair's left endpoint
lies in `[lo, hi]`, `J_mid ≤ Σ_{d ∉ spent} stripMaxMult`. -/
theorem middleCount_le_stripBudget {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ) {lo hi : ℤ}
    (hstrip : ∀ p ∈ middlePairs A M W, p.1 ∈ Finset.Icc lo hi) :
    middleCount A S M W
      ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
          stripMaxMult S W lo hi d := by
  apply middleSum_le_capBudget hA hL hR hLM hRM W
  intro p hp
  have h := anchorMultiplicity_le_stripMaxMult (S := S) (W := W)
    (d := p.2 - p.1) (hstrip p hp)
  simpa using h

/-- Strip budget is at most the sharper budget `B`. -/
theorem stripBudget_le_sharpBudget (S L R : Finset ℤ) (W : ℕ)
    (lo hi : ℤ) :
    (∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
        stripMaxMult S W lo hi d)
      ≤ sharpBudget S L R W :=
  Finset.sum_le_sum fun d _ => stripMaxMult_le_maxMult S W lo hi d

/-- The strip floor persists: if an anchor cluster `C` fits inside
the anchor interval of some strip location `x` at lag `d`, the strip
cap at `d` is at least `|C|`.  At endpoint anchors the endpoint
cluster itself fits, which is why strip restriction gains nothing
there in exact computation (`THRESHOLD.md`). -/
theorem cluster_le_stripMaxMult {S C : Finset ℤ} {W : ℕ}
    {lo hi x d : ℤ} (hx : x ∈ Finset.Icc lo hi)
    (hC : ∀ t ∈ C, t ∈ S ∧ x + d - (W : ℤ) ≤ t ∧ t ≤ x) :
    C.card ≤ stripMaxMult S W lo hi d := by
  have hsub : C ⊆ S.filter (fun s => s ≤ x ∧ x + d ≤ s + W) := by
    intro t ht
    rw [Finset.mem_filter]
    obtain ⟨htS, ht1, ht2⟩ := hC t ht
    exact ⟨htS, ht2, by omega⟩
  calc C.card ≤ (S.filter (fun s => s ≤ x ∧ x + d ≤ s + W)).card :=
        Finset.card_le_card hsub
    _ = anchorMultiplicity S W x (x + d) := rfl
    _ ≤ stripMaxMult S W lo hi d :=
        anchorMultiplicity_le_stripMaxMult hx

/-- Weighted anchor multiplicity: total weight of anchors whose
window contains both points. -/
def weightedMultiplicity (S : Finset ℤ) (W : ℕ) (w : ℤ → ℕ)
    (x y : ℤ) : ℕ :=
  ∑ s ∈ S.filter (fun s => s ≤ x ∧ y ≤ s + W), w s

/-- Weighted maximal multiplicity at lag `d`: maximal total weight of
anchors in an interval of length `W - d`. -/
def weightedMaxMult (S : Finset ℤ) (W : ℕ) (w : ℤ → ℕ) (d : ℤ) : ℕ :=
  S.sup fun s =>
    ∑ t ∈ S.filter (fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d), w t

/-- Weighted multiplicity cap: sliding the counted anchor interval
right to its least anchor does not decrease total weight. -/
theorem weightedMultiplicity_le_weightedMaxMult (S : Finset ℤ)
    (W : ℕ) (w : ℤ → ℕ) (x y : ℤ) :
    weightedMultiplicity S W w x y
      ≤ weightedMaxMult S W w (y - x) := by
  rw [weightedMultiplicity]
  by_cases hempty : (S.filter fun s => s ≤ x ∧ y ≤ s + W) = ∅
  · rw [hempty]; simp
  · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_of_ne_empty hempty
    set T := S.filter (fun s => s ≤ x ∧ y ≤ s + W) with hT
    have hne : T.Nonempty := ⟨s₀, hs₀⟩
    have hmin_mem : T.min' hne ∈ T := Finset.min'_mem T hne
    have hmin_props : T.min' hne ∈ S ∧ T.min' hne ≤ x ∧
        y ≤ T.min' hne + W := Finset.mem_filter.mp hmin_mem
    have hsub : T ⊆ S.filter
        (fun t => T.min' hne ≤ t ∧
          t ≤ T.min' hne + (W : ℤ) - (y - x)) := by
      intro t ht
      have htT := ht
      rw [hT, Finset.mem_filter] at ht
      rw [Finset.mem_filter]
      refine ⟨ht.1, Finset.min'_le T t htT, ?_⟩
      have hmin_le : y - (W : ℤ) ≤ T.min' hne := by omega
      omega
    calc ∑ s ∈ T, w s
        ≤ ∑ t ∈ S.filter
            (fun t => T.min' hne ≤ t ∧
              t ≤ T.min' hne + (W : ℤ) - (y - x)), w t :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ weightedMaxMult S W w (y - x) :=
          Finset.le_sup (f := fun s =>
            ∑ t ∈ S.filter
              (fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - (y - x)), w t)
            hmin_props.1

/-- **Weighted budget.** Weighted middle count is at most the sum of
weighted maximal multiplicities over unspent lags, for every weight
function `w`.  Whether some `w` makes this budget bind against
profile demand is the adversarial search of `THRESHOLD.md`; exact
computation there finds endpoint-heavy weights strictly worse than
uniform at searched scales. -/
theorem weightedMiddleCount_le_weightedBudget {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W : ℕ) (w : ℤ → ℕ) :
    (∑ p ∈ middlePairs A M W, weightedMultiplicity S W w p.1 p.2)
      ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
          weightedMaxMult S W w d :=
  middleSum_le_capBudget hA hL hR hLM hRM W _ _
    fun p _ => weightedMultiplicity_le_weightedMaxMult S W w p.1 p.2

/-- **Occupancy cap.** If anchors lie inside the Sidon set, the
maximal multiplicity at lag `d` is itself occupancy-limited:
`C(M_d, 2) ≤ W - d`.  Summed over lags this is the finite form of
the `Σ √(2(W-d)) ≈ (2√2/3) W^{3/2}` framework floor: a demand
beating the budget at all-A anchors must beat this cap sum, not
merely the naive `|S| · W`. -/
theorem choose_maxMult_le {A S : Finset ℤ} (hA : IsSidonDiff A)
    (hS : S ⊆ A) (W : ℕ) {d : ℤ} (_hd1 : 1 ≤ d) (_hdW : d ≤ W) :
    (maxMult S W d).choose 2 ≤ ((W : ℤ) - d).toNat := by
  by_cases hSempty : S = ∅
  · simp [maxMult, hSempty]
  · have hne : S.Nonempty := Finset.nonempty_of_ne_empty hSempty
    obtain ⟨s, hs, hsmax⟩ := Finset.exists_max_image S
      (fun s => (S.filter
        fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d).card) hne
    have hmaxEq : maxMult S W d
        = (S.filter fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d).card := by
      unfold maxMult
      exact le_antisymm (Finset.sup_le hsmax)
        (Finset.le_sup (f := fun s => (S.filter
          fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d).card) hs)
    set C := S.filter (fun t => s ≤ t ∧ t ≤ s + (W : ℤ) - d) with hC
    have hsub : posDiffs C ⊆ Finset.Icc 1 ((W : ℤ) - d) := by
      intro u hu
      rw [mem_posDiffs] at hu
      obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu
      rw [hC, Finset.mem_filter] at hx hy
      rw [Finset.mem_Icc]
      omega
    have hle := Finset.card_le_card hsub
    have hIcc : (Finset.Icc (1 : ℤ) ((W : ℤ) - d)).card
        = ((W : ℤ) - d).toNat := by
      rw [Int.card_Icc]
      congr 1
      omega
    have hcard : (posDiffs C).card = C.card.choose 2 :=
      card_posDiffs_eq_choose
        (sidon_subset hA
          ((Finset.filter_subset _ _).trans hS))
    rw [hmaxEq]
    omega

/-- Summed occupancy cap over unspent lags. -/
theorem sum_choose_maxMult_le {A S L R : Finset ℤ}
    (hA : IsSidonDiff A) (hS : S ⊆ A) (W : ℕ) :
    (∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
        (maxMult S W d).choose 2)
      ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
          ((W : ℤ) - d).toNat := by
  apply Finset.sum_le_sum
  intro d hd
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hd
  exact choose_maxMult_le hA hS W hd.1.1 hd.1.2

/-- **Cluster floor for the budget.** An anchor cluster `C ⊆ S` of
diameter at most `D` forces `M_d ≥ |C|` at every unspent lag
`d ≤ W - D`, hence
`B ≥ |C| · #{d ∈ [1, W-D] \ spent}`.  At endpoint anchors `C` is an
endpoint cluster: the budget cannot be made small by any per-lag
cap argument that must also price the cluster's own location. -/
theorem clusterFloor_le_sharpBudget {S L R C : Finset ℤ}
    (hC : C ⊆ S) (hne : C.Nonempty) (W : ℕ) {D : ℤ} (hD : 0 ≤ D)
    (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ D) :
    C.card * (Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W).card
      ≤ sharpBudget S L R W := by
  have hsub : Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W
      ⊆ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hd ⊢
    exact ⟨⟨hd.1.1, by omega⟩, hd.2⟩
  calc C.card * (Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W).card
      = ∑ _d ∈ Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W,
          C.card := by
        simp [Finset.sum_const, mul_comm]
    _ ≤ ∑ d ∈ Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W,
          maxMult S W d := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Finset.mem_sdiff, Finset.mem_Icc] at hd
        apply cluster_le_maxMult hC hne
        intro a ha b hb
        have h1 := hdiam a ha b hb
        omega
    _ ≤ sharpBudget S L R W :=
        Finset.sum_le_sum_of_subset hsub

/-- **Demand threshold (conditional no-go).** A Joint-1 demand `Dmd`
at or below the cluster floor cannot exceed the budget, so the
shortfall dichotomy (`shortfall_ge_excess`) cannot fire from it.
Firing at endpoint anchors therefore requires demand strictly above
`|C| · #{d ≤ W - diam C, d ∉ spent}` — in exact computation an
occupancy demand far above profile scale (`THRESHOLD.md`). -/
theorem not_demand_gt_sharpBudget_of_le_clusterFloor
    {S L R C : Finset ℤ} (hC : C ⊆ S) (hne : C.Nonempty) (W : ℕ)
    {D : ℤ} (hD : 0 ≤ D) (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ D)
    {Dmd : ℕ}
    (hDmd : Dmd ≤ C.card
      * (Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W).card) :
    ¬ Dmd > sharpBudget S L R W :=
  not_lt.mpr (le_trans hDmd
    (clusterFloor_le_sharpBudget hC hne W hD hdiam))

/-- Occupancy-demand form of the threshold: if profile demand is
bounded by `|S| · C(m, 2)` (per-window occupancy demand `m`) and
that bound is at or below the cluster floor, the dichotomy cannot
fire.  The threshold occupancy `m` is computed exactly in
`threshold_check.py`. -/
theorem not_occupancyDemand_gt_sharpBudget_of_le_clusterFloor
    {S L R C : Finset ℤ} (hC : C ⊆ S) (hne : C.Nonempty) (W : ℕ)
    {D : ℤ} (hD : 0 ≤ D) (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ D)
    {m : ℕ}
    (hm : S.card * m.choose 2 ≤ C.card
      * (Finset.Icc 1 ((W : ℤ) - D) \ spentDiffs L R W).card) :
    ¬ S.card * m.choose 2 > sharpBudget S L R W :=
  not_demand_gt_sharpBudget_of_le_clusterFloor hC hne W hD hdiam hm


/-! ## NEW bridges: spent = endpoint spend; unspent = middle + slack -/

theorem posDiffs_pos {S : Finset ℤ} {u : ℤ} (hu : u ∈ posDiffs S) :
    1 ≤ u := by
  rw [mem_posDiffs] at hu
  obtain ⟨x, _, y, _, hlt, rfl⟩ := hu
  omega

/-- The middle budget's short differences are the sharp budget's
spent lags, one endpoint at a time. -/
theorem shortDiffs_eq_inter (S : Finset ℤ) (W : ℕ) :
    shortDiffs S W = posDiffs S ∩ Finset.Icc 1 (W : ℤ) := by
  ext u
  simp only [shortDiffs, Finset.mem_filter, Finset.mem_inter,
    Finset.mem_Icc]
  constructor
  · rintro ⟨hu, huW⟩
    exact ⟨hu, posDiffs_pos hu, huW⟩
  · rintro ⟨hu, -, huW⟩
    exact ⟨hu, huW⟩

/-- **Bridge 1.** The anchored budget's spent set is exactly the
union of the middle budget's two endpoint spends.  The two budgets
were stated with different-looking spent notions; they are the
same set. -/
theorem spentDiffs_eq_union_shortDiffs (L R : Finset ℤ) (W : ℕ) :
    spentDiffs L R W = shortDiffs L W ∪ shortDiffs R W := by
  ext u
  simp only [spentDiffs, shortDiffs, Finset.mem_inter, Finset.mem_union,
    Finset.mem_Icc, Finset.mem_filter]
  constructor
  · rintro ⟨hu, hu1, huW⟩
    rcases hu with hu | hu
    · exact Or.inl ⟨hu, huW⟩
    · exact Or.inr ⟨hu, huW⟩
  · rintro (⟨hu, huW⟩ | ⟨hu, huW⟩)
    · exact ⟨Or.inl hu, posDiffs_pos hu, huW⟩
    · exact ⟨Or.inr hu, posDiffs_pos hu, huW⟩

/-- Endpoint spends are disjoint, so `|spent| = e_L + e_R`. -/
theorem card_spentDiffs {A L R : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hLR : Disjoint L R) (W : ℕ) :
    (spentDiffs L R W).card
      = (shortDiffs L W).card + (shortDiffs R W).card := by
  rw [spentDiffs_eq_union_shortDiffs, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro u huL huR
  exact (Finset.disjoint_left.mp
    (posDiffs_disjoint_of_disjoint hA hL hR hLR))
    (Finset.mem_filter.mp huL).1 (Finset.mem_filter.mp huR).1

/-- **Bridge 1, exact size.** The anchored budget sums `M_d` over a
domain of size exactly `q + slack`: the lags the middle owns plus
the lags nobody owns, where `q` and `slack` are the middle
budget's middle-pair count and slack at the same scale `H = W`.
No lag is double-counted and none is missing. -/
theorem card_unspent_eq {A L R M : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hM : M ⊆ A)
    (hLR : Disjoint L R) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (W : ℕ) :
    (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card
      = (middlePairs A M W).card
        + (Finset.Icc (1 : ℤ) (W : ℤ) \
            (shortDiffs L W ∪ shortDiffs R W
              ∪ middleDiffs A M W)).card := by
  have hmid := middle_budget_eq_add_slack (H := W)
    hA hL hR hM hLR hLM hRM
  have hspent := card_spentDiffs hA hL hR hLR W
  have hsub : spentDiffs L R W ⊆ Finset.Icc 1 (W : ℤ) :=
    Finset.inter_subset_right
  have hcard : (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card
      = W - (spentDiffs L R W).card := by
    rw [Finset.card_sdiff_of_subset hsub]
    simp
  omega

/-! ## NEW bridges: anchored count vs unanchored middle count -/

/-- If every middle-touching pair is seen by at least one anchor,
the unanchored middle count is at most the anchored count:
`q ≤ J_mid`.  The hypothesis is explicit because anchors can miss
pairs entirely (`μ = 0`); no anchor choice is claimed to satisfy
it at profile scale. -/
theorem middlePairs_card_le_middleCount_of_pos {A M S : Finset ℤ}
    {W : ℕ}
    (hpos : ∀ p ∈ middlePairs A M W,
      1 ≤ anchorMultiplicity S W p.1 p.2) :
    (middlePairs A M W).card ≤ middleCount A S M W := by
  calc (middlePairs A M W).card
      = ∑ _p ∈ middlePairs A M W, 1 := by simp
    _ ≤ middleCount A S M W := Finset.sum_le_sum hpos

/-- Unconditionally `J_mid ≤ |S| · q`: each middle-touching pair is
seen by at most all anchors. -/
theorem middleCount_le_card_mul_middlePairs_card
    (A M S : Finset ℤ) (W : ℕ) :
    middleCount A S M W ≤ S.card * (middlePairs A M W).card := by
  calc middleCount A S M W
      ≤ ∑ _p ∈ middlePairs A M W, S.card :=
        Finset.sum_le_sum fun p _ =>
          Finset.card_filter_le _ _
    _ = S.card * (middlePairs A M W).card := by
        simp [Finset.sum_const, mul_comm]

/-! ## Master finite assembly -/

/-- **Mechanism assembly (finite, unconditional).**  One theorem,
explicit hypotheses, every proved budget at one scale `W`:
middle spend-once identity; anchored chain
`J_mid ≤ B_strip ≤ B ≤ (W − |spent|)·|S|`; exact slack split
`B = J_mid + unseen + locgap`; full/naive anchored budgets and
`J = pairCount`; weighted budget for every `w`; occupancy cap sum;
cluster floor; and `|unspent| = q + slack`.  Hypotheses beyond
Sidon/disjointness are exactly the strip location of middle-pair
owners, `S ⊆ A` (occupancy cap), and the anchor cluster `C`
(floor).  No demand, excess, `ε`, `δ`, or coefficient is asserted:
this is the budget side only, complete as stated. -/
theorem mechanism_assembly {A L R M S C : Finset ℤ} {W : ℕ}
    {lo hi D : ℤ} (w : ℤ → ℕ)
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A) (hM : M ⊆ A)
    (hLR : Disjoint L R) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (hS : S ⊆ A)
    (hstrip : ∀ p ∈ middlePairs A M W, p.1 ∈ Finset.Icc lo hi)
    (hC : C ⊆ S) (hCne : C.Nonempty) (hD : 0 ≤ D)
    (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ D) :
    ((shortDiffs L W).card + (shortDiffs R W).card
        + (middlePairs A M W).card
        + (Finset.Icc (1 : ℤ) (W : ℤ) \
            (shortDiffs L W ∪ shortDiffs R W
              ∪ middleDiffs A M W)).card = W)
    ∧ (middleCount A S M W
        ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
            stripMaxMult S W lo hi d)
    ∧ ((∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
            stripMaxMult S W lo hi d)
        ≤ sharpBudget S L R W)
    ∧ (sharpBudget S L R W
        ≤ (W - (spentDiffs L R W).card) * S.card)
    ∧ (sharpBudget S L R W = middleCount A S M W
        + ∑ d ∈ (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W)
              \ (middlePairs A M W).image (fun p => p.2 - p.1),
            maxMult S W d
        + ∑ p ∈ middlePairs A M W,
            (maxMult S W (p.2 - p.1)
              - anchorMultiplicity S W p.1 p.2))
    ∧ (pairCount A S W ≤ fullBudget S W)
    ∧ (anchoredCount A S W = pairCount A S W)
    ∧ (anchoredCount A S W ≤ S.card * W)
    ∧ ((∑ p ∈ middlePairs A M W,
          weightedMultiplicity S W w p.1 p.2)
        ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
            weightedMaxMult S W w d)
    ∧ ((∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
          (maxMult S W d).choose 2)
        ≤ ∑ d ∈ Finset.Icc 1 (W : ℤ) \ spentDiffs L R W,
            ((W : ℤ) - d).toNat)
    ∧ (C.card * (Finset.Icc 1 ((W : ℤ) - D)
          \ spentDiffs L R W).card
        ≤ sharpBudget S L R W)
    ∧ ((Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card
        = (middlePairs A M W).card
          + (Finset.Icc (1 : ℤ) (W : ℤ) \
              (shortDiffs L W ∪ shortDiffs R W
                ∪ middleDiffs A M W)).card) :=
  ⟨middle_budget_eq_add_slack hA hL hR hM hLR hLM hRM,
   middleCount_le_stripBudget hA hL hR hLM hRM W hstrip,
   stripBudget_le_sharpBudget S L R W lo hi,
   sharpBudget_le W,
   sharpBudget_eq_middleCount_add_slack hA hL hR hLM hRM W,
   pairCount_le_fullBudget hA W,
   anchoredCount_eq_sum_pairs A S W,
   anchoredCount_le hA W,
   weightedMiddleCount_le_weightedBudget hA hL hR hLM hRM W w,
   sum_choose_maxMult_le hA hS W,
   clusterFloor_le_sharpBudget hC hCne W hD hdiam,
   card_unspent_eq hA hL hR hM hLR hLM hRM W⟩

/-- **Mechanism dichotomy (finite, conditional on demands).**
Middle demands `E, Q` exceeding `W` by `Δ` pay `Δ` as combined
endpoint/middle shortfall; anchored demand `D` pays `D − B` as
anchored shortfall; and a demand at or below the cluster floor
provably cannot exceed `B` at all, so the anchored side cannot
fire from it.  Supplying demands that fire — at any scale, with
uniform excess — is the open Joint-1/Joint-2 content; none is
supplied here.  In particular no locgap lower bound is used:
firing requires beating the whole budget `B`, locgap included. -/
theorem mechanism_dichotomy {A L R M S C : Finset ℤ} {W : ℕ}
    {D : ℤ} (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hM : M ⊆ A) (hLR : Disjoint L R) (hLM : Disjoint L M)
    (hRM : Disjoint R M) (hC : C ⊆ S) (hCne : C.Nonempty)
    (hD : 0 ≤ D) (hdiam : ∀ a ∈ C, ∀ b ∈ C, b - a ≤ D)
    (E Q Δ : ℤ) (hdemand : (W : ℤ) + Δ ≤ E + Q) (Dmd : ℕ) :
    (Δ ≤ (E - ((shortDiffs L W).card
              + (shortDiffs R W).card : ℕ))
          + (Q - (middlePairs A M W).card))
    ∧ (Dmd - sharpBudget S L R W
        ≤ Dmd - middleCount A S M W)
    ∧ (Dmd ≤ C.card * (Finset.Icc 1 ((W : ℤ) - D)
            \ spentDiffs L R W).card
        → ¬ sharpBudget S L R W < Dmd) :=
  ⟨middle_shortfall_ge_excess hA hL hR hM hLR hLM hRM E Q Δ hdemand,
   anchored_shortfall_ge_excess hA hL hR hLM hRM W Dmd,
   fun hle => not_demand_gt_sharpBudget_of_le_clusterFloor
     hC hCne W hD hdiam hle⟩

/-! ## Transfer: fc sum-form Sidon on `ℕ` → difference form on `ℤ` -/

/-- Admissible sets (fc `IsSidon`, sum form, on `ℕ`) feed the
finite mechanism (difference form, on `ℤ`) under the cast, with
no normalization change. -/
theorem isSidonDiff_image_ofNat {A : Finset ℕ}
    (hA : IsSidon (A : Set ℕ)) :
    IsSidonDiff (A.image fun n : ℕ => (n : ℤ)) := by
  intro a ha b hb c hc d hd h
  simp only [Finset.mem_image] at ha hb hc hd
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  have hsum : a' + d' = c' + b' := by
    have h' : ((a' + d' : ℕ) : ℤ) = ((c' + b' : ℕ) : ℤ) := by
      push_cast
      omega
    exact_mod_cast h'
  have hmem : ∀ n ∈ A, n ∈ (A : Set ℕ) := fun n hn =>
    Finset.mem_coe.mpr hn
  rcases hA a' (hmem a' ha') c' (hmem c' hc') d' (hmem d' hd')
      b' (hmem b' hb') hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by exact_mod_cast h1, by exact_mod_cast h2.symm⟩
  · exact Or.inr ⟨by exact_mod_cast h1, by exact_mod_cast h2.symm⟩

/-- Non-vacuity control for the corrected definition: the
homometric witness is Sidon in difference form.  (Under the
merged stack's second disjunct this would be false, as it is for
every set with at least two elements.) -/
theorem isSidonDiff_exA : IsSidonDiff exA := by
  have himg : exA = ({0, 1, 4, 10, 12, 17} : Finset ℕ).image
      (fun n : ℕ => (n : ℤ)) := by decide
  rw [himg]
  exact isSidonDiff_image_ofNat (by decide)

theorem isSidonDiff_exB : IsSidonDiff exB := by
  have himg : exB = ({0, 1, 8, 11, 13, 17} : Finset ℕ).image
      (fun n : ℕ => (n : ℤ)) := by decide
  rw [himg]
  exact isSidonDiff_image_ofNat (by decide)

/-! ## Two-joint layer (PR #28, restated in this namespace) -/

section TwoJointLayer

variable {ι : Type*} (size : ι → ℕ) (P d : ι → ℝ)

/-- Qualitative joint saturation impossibility: no sequence with size
tending to infinity makes both `P` and `d` vanish. -/
def NoJointSaturation : Prop :=
  ∀ seq : ℕ → ι, Tendsto (size ∘ seq) atTop atTop →
    ¬ (Tendsto (P ∘ seq) atTop (𝓝 0) ∧ Tendsto (d ∘ seq) atTop (𝓝 0))

/-- Uniform defect: one fixed `δ > 0` works for all large indices. -/
def UniformDefect : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ x : ι, N₀ ≤ size x → P x < δ → δ ≤ d x

/-- **The compression lemma.**  Qualitative joint saturation
impossibility is equivalent to a uniform positive defect.  The forward
direction is the counterexample sequence at `δ = 1/(j+1)`, `N₀ = j`:
if no uniform `δ` exists, those choices produce a sequence with
`P → 0` and `d → 0` by squeezing. -/
theorem noJointSaturation_iff_uniformDefect
    (hP : ∀ x, 0 ≤ P x) (hd : ∀ x, 0 ≤ d x) :
    NoJointSaturation size P d ↔ UniformDefect size P d := by
  constructor
  · intro h
    by_contra hcon
    -- No uniform δ: at δ = 1/(j+1), N₀ = j there is a counterexample.
    have hex : ∀ j : ℕ, ∃ x : ι, j ≤ size x ∧
        P x < 1 / (j + 1 : ℝ) ∧ d x < 1 / (j + 1 : ℝ) := by
      intro j
      by_contra hj
      push Not at hj
      exact hcon ⟨1 / (j + 1 : ℝ), by positivity, j,
        fun x hx hPx => hj x hx hPx⟩
    choose seq hsize hPseq hdseq using hex
    apply h seq
    · -- size ∘ seq → ∞ since size (seq j) ≥ j.
      rw [tendsto_atTop]
      intro b
      filter_upwards [eventually_ge_atTop b] with j hj
      exact le_trans hj (hsize j)
    · constructor <;> refine squeeze_zero (fun j => ?_) (fun j => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      · exact hP _
      · exact le_of_lt (hPseq j)
      · exact hd _
      · exact le_of_lt (hdseq j)
  · rintro ⟨δ, hδ, N₀, hδ'⟩ seq hsize ⟨hP0, hd0⟩
    have h1 : ∀ᶠ j in atTop, N₀ ≤ size (seq j) :=
      (tendsto_atTop.1 hsize) N₀
    have h2 : ∀ᶠ j in atTop, P (seq j) < δ :=
      (tendsto_order.1 hP0).2 δ hδ
    have h3 : ∀ᶠ j in atTop, d (seq j) < δ :=
      (tendsto_order.1 hd0).2 δ hδ
    obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
    exact absurd (hδ' (seq j) hj1 hj2) (not_le_of_gt hj3)

noncomputable def ceiling : ℝ := 2 * Real.sqrt 2 / 3

noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)

noncomputable def score (N : ℕ) (A : Finset ℕ) : ℝ :=
  ((A.card : ℝ) - Real.sqrt N) / scale N

def Admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ)

/-- The pinned target: one fixed `ε > 0` below the ceiling, eventually.
This is what Joint 1 + Joint 2 would prove; it is not proved here. -/
def Target : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    Admissible N A →
      (A.card : ℝ) ≤ Real.sqrt N + (ceiling - ε) * scale N

variable (P d : ℕ → Finset ℕ → ℝ)

/-- **Joint 1 (open).**  Approaching the ceiling from below at rate
`1/(j+1)` forces the endpoint+middle profile (`P → 0`) and vanishing
normalized short-distance defect (`d → 0`).  `P` must see the middle:
the endpoint counterexample rules out an endpoints-only `P`. -/
def Joint1 : Prop :=
  ∀ (Ns : ℕ → ℕ) (As : ℕ → Finset ℕ),
    (∀ j : ℕ, Admissible (Ns j) (As j)) →
    Tendsto Ns atTop atTop →
    (∀ j : ℕ, ceiling - 1 / (j + 1 : ℝ) < score (Ns j) (As j)) →
    Tendsto (fun j => P (Ns j) (As j)) atTop (𝓝 0) ∧
    Tendsto (fun j => d (Ns j) (As j)) atTop (𝓝 0)

/-- **Joint 2 (open).**  No admissible sequence with `N → ∞` saturates
both joints: the middle short distances the endpoints have not spent,
each spendable once, force a positive normalized defect whenever the
profile is forced.  Stated qualitatively; the uniform form is
`uniformDefect_of_joint2` below. -/
def Joint2 : Prop :=
  ∀ (Ns : ℕ → ℕ) (As : ℕ → Finset ℕ),
    (∀ j : ℕ, Admissible (Ns j) (As j)) →
    Tendsto Ns atTop atTop →
    ¬ (Tendsto (fun j => P (Ns j) (As j)) atTop (𝓝 0) ∧
       Tendsto (fun j => d (Ns j) (As j)) atTop (𝓝 0))

/-- Joint 2 in uniform form: one fixed `δ > 0`, eventually
`P < δ → d ≥ δ`, on the admissible domain.  This is the abstract
compression lemma applied to the admissible subtype; `P` and `d` enter
as independent interfaces. -/
theorem uniformDefect_of_joint2
    (hP : ∀ N A, Admissible N A → 0 ≤ P N A)
    (hd : ∀ N A, Admissible N A → 0 ≤ d N A)
    (h2 : Joint2 P d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      Admissible N A → P N A < δ → δ ≤ d N A := by
  have h := (noJointSaturation_iff_uniformDefect
    (fun x : {x : ℕ × Finset ℕ // Admissible x.1 x.2} => x.1.1)
    (fun x => P x.1.1 x.1.2) (fun x => d x.1.1 x.1.2)
    (fun x => hP _ _ x.2) (fun x => hd _ _ x.2)).1
  have hsat : NoJointSaturation
      (fun x : {x : ℕ × Finset ℕ // Admissible x.1 x.2} => x.1.1)
      (fun x => P x.1.1 x.1.2) (fun x => d x.1.1 x.1.2) := by
    intro seq hsize hlim
    exact h2 (fun j => (seq j).1.1) (fun j => (seq j).1.2)
      (fun j => (seq j).2) hsize hlim
  obtain ⟨δ, hδ, N₀, hδ'⟩ := h hsat
  exact ⟨δ, hδ, N₀, fun N hN A hA hPA =>
    hδ' ⟨(N, A), hA⟩ hN hPA⟩

/-- **Composition (conditional, labeled).**  Joint 1 + Joint 2 imply the
target with one fixed `ε > 0`.  Proof is the counterexample sequence:
if no fixed `ε` works, `ε = 1/(j+1)`, `N₀ = j` give admissible sets
approaching the ceiling, Joint 1 forces `P, d → 0`, and Joint 2 forbids
exactly that.  Neither joint is proved here; no coefficient is claimed
until both are. -/
theorem target_of_joints (h1 : Joint1 P d) (h2 : Joint2 P d) : Target := by
  by_contra hcon
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∃ A : Finset ℕ, j + 1 ≤ N ∧ Admissible N A ∧
      ceiling - 1 / (j + 1 : ℝ) < score N A := by
    intro j
    by_contra hj
    push Not at hj
    apply hcon
    refine ⟨1 / (j + 1 : ℝ), by positivity, j + 1, fun N hN A hA => ?_⟩
    have hscore := hj N A hN hA
    -- score ≤ ceiling − 1/(j+1) unfolds to the target inequality at ε.
    have hscale : 0 < scale N := by
      unfold scale
      apply Real.rpow_pos_of_pos
      exact_mod_cast (by omega : 0 < N)
    unfold score at hscore
    rw [div_le_iff₀ hscale] at hscore
    linarith
  choose Ns As hNsize hAdm hscore using hex
  have hNlim : Tendsto Ns atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact le_trans hj (le_trans (Nat.le_succ j) (hNsize j))
  exact h2 Ns As hAdm hNlim (h1 Ns As hAdm hNlim hscore)



end TwoJointLayer

/-! ## Composition: finite excess ⇒ normalized defect ⇒ Target

The defect interface `d` is not abstract here: a
`FiniteExcessWitness` pins `d`-value to the normalized anchored
shortfall `(D − J_mid)/W` of explicit finite data whose demand
`D` beats the full budget `B` by `Δ`.  The budget theorem then
forces `δ ≤ Δ/W ≤ d`-value.  What remains open is exactly the
uniform supply of such witnesses when the profile deviation `P`
is small, plus Joint 1.  Both are explicit hypotheses below. -/

/-- Normalized anchored shortfall at scale `W`. -/
noncomputable def normalizedShortfall (D J W : ℕ) : ℝ :=
  ((D : ℝ) - (J : ℝ)) / (W : ℝ)

/-- Finite excess converts to normalized defect, with no loss:
demand beating the full budget `B` by `Δ` forces normalized
shortfall at least `Δ/W`. -/
theorem normalizedShortfall_ge {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M)
    {W D Δ : ℕ} (hW : 0 < W)
    (hexcess : sharpBudget S L R W + Δ ≤ D) :
    (Δ : ℝ) / (W : ℝ)
      ≤ normalizedShortfall D (middleCount A S M W) W := by
  have hJ := middleCount_le_sharpBudget (S := S)
    hA hL hR hLM hRM W
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : (sharpBudget S L R W : ℝ) + (Δ : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hexcess
  have h2 : (middleCount A S M W : ℝ)
      ≤ (sharpBudget S L R W : ℝ) := by exact_mod_cast hJ
  unfold normalizedShortfall
  rw [div_le_iff₀ hW', div_mul_cancel₀ _ (ne_of_gt hW')]
  linarith

/-- A finite excess witness for defect value `dval` at level `δ`:
explicit Sidon data, explicit demand beating the full budget,
`δ ≤ Δ/W`, and `dval` pinned to the normalized shortfall.
Supplying these uniformly is the open gate; the witness must
beat `B` whole — unseen lags and locgap included — so no
locgap quantization is hidden in the interface. -/
def FiniteExcessWitness (δ dval : ℝ) : Prop :=
  ∃ (A L R M S : Finset ℤ) (W D Δ : ℕ),
    IsSidonDiff A ∧ L ⊆ A ∧ R ⊆ A
      ∧ Disjoint L M ∧ Disjoint R M
      ∧ sharpBudget S L R W + Δ ≤ D
      ∧ 0 < W
      ∧ δ ≤ (Δ : ℝ) / (W : ℝ)
      ∧ dval = normalizedShortfall D (middleCount A S M W) W

/-- A finite excess witness bounds the defect value below by `δ`.
This is the finite mechanism doing the work; everything else in
the composition is quantifier management. -/
theorem le_of_finiteExcessWitness {δ dval : ℝ}
    (h : FiniteExcessWitness δ dval) : δ ≤ dval := by
  obtain ⟨A, L, R, M, S, W, D, Δ, hA, hL, hR, hLM, hRM,
    hexcess, hW, hδΔ, hdval⟩ := h
  rw [hdval]
  exact le_trans hδΔ
    (normalizedShortfall_ge hA hL hR hLM hRM hW hexcess)

/-- Uniform finite excess (explicit open hypothesis) implies
Joint 2 for the pinned defect interface. -/
theorem joint2_of_finite_excess {P d : ℕ → Finset ℕ → ℝ}
    (h : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      Admissible N A → P N A < δ → FiniteExcessWitness δ (d N A)) :
    Joint2 P d := by
  obtain ⟨δ, hδ, N₀, hδ'⟩ := h
  intro Ns As hAdm hNlim ⟨hP0, hd0⟩
  have h1 : ∀ᶠ j in atTop, N₀ ≤ Ns j :=
    (tendsto_atTop.1 hNlim) N₀
  have h2 : ∀ᶠ j in atTop, P (Ns j) (As j) < δ :=
    (tendsto_order.1 hP0).2 δ hδ
  have h3 : ∀ᶠ j in atTop, d (Ns j) (As j) < δ :=
    (tendsto_order.1 hd0).2 δ hδ
  obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
  have hle := le_of_finiteExcessWitness
    (hδ' (Ns j) hj1 (As j) (hAdm j) hj2)
  linarith

/-- **Composition (conditional, labeled).**  Joint 1 (open) plus
uniform finite excess over the full anchored budget (open)
imply the pinned Target with one fixed `ε > 0`.  The finite
mechanism above is proved; the two hypotheses are exactly the
remaining mathematical content, stated with no slack hidden in
definitions.  No coefficient is claimed until both hypotheses
are discharged. -/
theorem target_of_joint1_and_finite_excess
    {P d : ℕ → Finset ℕ → ℝ} (h1 : Joint1 P d)
    (h : ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      Admissible N A → P N A < δ → FiniteExcessWitness δ (d N A)) :
    Target :=
  target_of_joints P d h1 (joint2_of_finite_excess h)

#print axioms mechanism_assembly
#print axioms mechanism_dichotomy
#print axioms card_unspent_eq
#print axioms spentDiffs_eq_union_shortDiffs
#print axioms middleCount_le_sharpBudget
#print axioms middle_budget_eq_add_slack
#print axioms anchoredCount_le
#print axioms lagMultiset_not_determine_anchoredCount
#print axioms middleSum_le_capBudget
#print axioms clusterFloor_le_sharpBudget
#print axioms sum_choose_maxMult_le
#print axioms width_priced_partition
#print axioms isSidonDiff_image_ofNat
#print axioms isSidonDiff_exA
#print axioms noJointSaturation_iff_uniformDefect
#print axioms target_of_joints
#print axioms le_of_finiteExcessWitness
#print axioms target_of_joint1_and_finite_excess

end SidonMechanism
