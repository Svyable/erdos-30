/-
  Erdős #30 — Joint 2 sharper anchored budget
  (research, internal; NO ε, NO δ, NO D-gap, NO coefficient for #30
  claimed).

  Residual from PR #36 (`research/joint2-anchored/ANCHORED-WINDOW.md`
  §5.1): the naive anchored budget `J(A,S,W) ≤ |S|·W` is loose at
  every standard scale.  Prove the multiplicity-weighted budget

      J_mid ≤ Σ_{d ≤ W, d ∉ spent} M_d,
      M_d = max_x μ_S(x, x+d),

  for the middle-touching part of `J`, with endpoint-spent lags
  excluded by owner uniqueness, and compare against Joint-1 demand.
  This file proves that budget exactly, with an exact slack
  decomposition.  Whether Joint-1 profile demand can exceed it is
  NOT proved here and is not claimed; computation
  (`sharp_check.py`) shows the budget is still loose at
  endpoint-point anchors and tightest (ratio ≈ 0.89 in the searched
  grid, evidence only) at uniform grid anchors — which are nearly
  lag-only and hence nearly blind in the PR #36 sense; see the
  tightness/location-sensitivity tradeoff in `SHARPER-BUDGET.md`.  See
  `SHARPER-BUDGET.md` for the exact status and the residual.

  Mechanism: a Sidon set spends each positive lag at most once
  (owner uniqueness).  A middle-touching short pair therefore owns a
  lag `d ∈ [1,W]` that no endpoint-internal pair owns, and its anchor
  multiplicity `μ_S(x,y)` is at most the maximum multiplicity `M_d`
  of any pair at lag `d`.  Summing over the distinct owned lags
  gives the budget.  `M_d` is defined without quantifying over all
  locations: `μ_S(x,x+d)` counts anchors in an interval of length
  `W-d`, and the maximum is attained at an interval whose left
  endpoint is an anchor, so

      M_d = max_{s ∈ S} #{t ∈ S : s ≤ t ≤ s + W - d}.

  Sidon finite core restated from PR #36 / PR #30, not imported.
  Conditional/spec-level internal research, not submission-ready.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace Joint2AnchoredSharp

/-- Sidon in difference form (same as PR #36 `Joint2Anchored.IsSidonDiff`). -/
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
theorem shortfall_ge_excess {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W D : ℕ) :
    D - sharpBudget S L R W ≤ D - middleCount A S M W := by
  have h := middleCount_le_sharpBudget (S := S) hA hL hR hLM hRM W
  omega

#print axioms middleCount_le_sharpBudget
#print axioms sharpBudget_eq_middleCount_add_slack
#print axioms pairCount_le_fullBudget
#print axioms sharpBudget_le
#print axioms shortfall_ge_excess
#print axioms cluster_le_maxMult

end Joint2AnchoredSharp
