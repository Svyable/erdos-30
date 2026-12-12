/-
  Erdős #30 — Joint 2 owner-location cap: clustered argmaxima vs
  internal lag capacity (research, internal; NO ε, NO δ, NO D-gap,
  NO coefficient for #30 claimed).

  Residual from the budget-threshold PR (stacked on PR #36,
  `research/joint2-threshold/THRESHOLD.md` §5.1): per-lag caps price
  each lag's best (argmax) location independently; owner locations
  `x_d` cannot simultaneously sit at their argmaxima, because
  cross-differences between owner pairs and a separated cluster must
  all be distinct positive differences of the Sidon set — they are
  charged against the cluster's internal lag capacity.  This file
  formalises that joint cap and the resulting demand dichotomy:

  * `crossCap`: clusters `C ⊆ [a, a+D]`, `X ⊆ [b, b+H]` inside a
    Sidon set, separated (`a + D < b`), satisfy
    `|C| * |X| ≤ D + H + 1` — cross-differences `x - c` are distinct
    integers in an interval of length `D + H`.
  * `clustered_owner_cap`: the same cap for a family of owners with
    distinct left endpoints clustered in `[b, b+H]`.
  * `matching_owner_cap`: clustered owners with distinct left AND
    right endpoints and lags `> H` satisfy `|P|^2 ≤ H + W` — the
    `|P|^2` cross-differences `y_q - x_p` are distinct in `[1, H+W]`.
  * `middleCount_add_mul_far_le_sharpBudget`: owners whose
    multiplicity falls at least `r` below their lag's argmax cap
    (`farArgmaxPairs`) each pay `r` of location gap:
    `J_mid + r * |far| ≤ B`.  The complementary near-argmax owners
    are exactly the ones that would have to cluster at argmaxima.
  * `joint_demand_dichotomy`: if near-argmax owners are clustered
    in `[b, b+H]` with distinct left endpoints and a separated
    cluster `C` sits below, then demand `Dmd ≤ J_mid` and owner
    count `K ≤ |middlePairs|` jointly satisfy
    `|C| * (Dmd + r * K) ≤ |C| * B + r * (D + H + 1)`.
    Either demand/owner-count is capped below the per-lag budget,
    or near-argmax owners are NOT clustered with distinct lefts —
    the dichotomy's hypotheses are the content, and exact
    computation (`owner_cap_check.py`, Bose–Chowla/greedy) finds
    them failing/vacuous at searched scales: near-argmax owners are
    few but share left endpoints (degree up to 21) and the proved
    cap `(D+H+1)/|C|` is far above their actual count, so this cap
    shape does not flip the budget there.  See `OWNER-CAP.md`.
    No demand excess is claimed.

  Sidon finite core restated from the PR #36 stack, not imported.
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

namespace Joint2OwnerCap


/-- Sidon in difference form (same as PR #36 `Joint2Anchored.IsSidonDiff`). -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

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


/-! ## Master per-lag cap lemma

Every budget of the form `J_mid ≤ Σ_{d ∉ spent} cap d` factors
through owner uniqueness plus a per-pair cap bound.  Sharpening the
budget is therefore exactly the problem of exhibiting a cap function
that (a) bounds the multiplicity of every middle-touching pair at its
lag and (b) sums to less than `Σ M_d` against profile demand.  A cap
depending only on `(S, W, d)` through interval occupancy is `M_d`
itself; strip and weighted caps below use extra data (owner region,
anchor weights) and are the two sanctioned instances. -/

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


/-! ## Internal lag capacity of clustered sets (cross-difference cap) -/

/-- **Cross-difference cap.** Two clusters inside a Sidon set,
`C ⊆ [a, a+D]` and `X ⊆ [b, b+H]`, separated by `a + D < b`, satisfy
`|C| * |X| ≤ D + H + 1`: the cross-differences `x - c` are pairwise
distinct (owner uniqueness) positive integers in an interval of
length `D + H`.  This is the internal lag capacity a clustered
family of owner locations is charged against: a large separated
cluster below forces few distinct owner locations in a short
interval above it. -/
theorem crossCap {A C X : Finset ℤ} (hA : IsSidonDiff A)
    (hC : C ⊆ A) (hX : X ⊆ A) {a b : ℤ} {D H : ℕ}
    (hCint : C ⊆ Finset.Icc a (a + D))
    (hXint : X ⊆ Finset.Icc b (b + H))
    (hsep : a + (D : ℤ) < b) :
    C.card * X.card ≤ D + H + 1 := by
  have hmaps : ∀ p ∈ C ×ˢ X,
      p.2 - p.1 ∈ Finset.Icc (b - (a + D)) (b + H - a) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have hc := Finset.mem_Icc.mp (hCint hp.1)
    have hx := Finset.mem_Icc.mp (hXint hp.2)
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1) ↑(C ×ˢ X) := by
    intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_product] at hp hq
    have hc := Finset.mem_Icc.mp (hCint hp.1)
    have hx := Finset.mem_Icc.mp (hXint hp.2)
    have h := owner_unique hA (hC hp.1) (hX hp.2) (hC hq.1) (hX hq.2)
      hpq (by omega)
    exact Prod.ext h.1 h.2
  have hle := Finset.card_le_card_of_injOn
    (fun p : ℤ × ℤ => p.2 - p.1) hmaps hinj
  rw [Finset.card_product] at hle
  have hIcc : (Finset.Icc (b - (a + (D : ℤ))) (b + (H : ℤ) - a)).card
      = D + H + 1 := by
    rw [Int.card_Icc]
    have : b + (H : ℤ) - a + 1 - (b - (a + (D : ℤ)))
        = ((D + H + 1 : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_one]; omega
    rw [this, Int.toNat_natCast]
  omega

/-- **Clustered owner cap.** A family `P` of owners (pairs with left
endpoints in the Sidon set `A`) whose left endpoints are distinct
and clustered in `[b, b+H]`, with a separated cluster
`C ⊆ A ∩ [a, a+D]`, `a + D < b`, below, satisfies
`|C| * |P| ≤ D + H + 1`.  Distinctness of left endpoints is
essential: owners sharing a left endpoint are not counted here, and
exact computation shows that sharing is exactly what happens at
argmaxima (`OWNER-CAP.md`). -/
theorem clustered_owner_cap {A C : Finset ℤ} {P : Finset (ℤ × ℤ)}
    (hA : IsSidonDiff A) (hC : C ⊆ A) {a b : ℤ} {D H : ℕ}
    (hCint : C ⊆ Finset.Icc a (a + D))
    (hsep : a + (D : ℤ) < b)
    (hleftA : ∀ p ∈ P, p.1 ∈ A)
    (hleftInt : ∀ p ∈ P, p.1 ∈ Finset.Icc b (b + H))
    (hinj : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) ↑P) :
    C.card * P.card ≤ D + H + 1 := by
  have hXsub : P.image Prod.fst ⊆ A := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hleftA p hp
  have hXint : P.image Prod.fst ⊆ Finset.Icc b (b + H) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact hleftInt p hp
  have h := crossCap hA hC hXsub hCint hXint hsep
  rwa [Finset.card_image_of_injOn hinj] at h

/-- **Matching owner cap (internal lag capacity, no cluster).**
Clustered short owners with distinct left and right endpoints and
lags `> H` satisfy `|P|^2 ≤ H + W`: the cross-differences
`y_q - x_p` over all ordered owner pairs `(p, q)` are pairwise
distinct (owner uniqueness plus endpoint distinctness) integers in
`[1, H + W]`.  Without endpoint distinctness this is false in
general — computation exhibits blocks with far more than
`√(H+W)` owners sharing endpoints (`OWNER-CAP.md`). -/
theorem matching_owner_cap {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    (hA : IsSidonDiff A) {W : ℕ} (hP : P ⊆ shortPairs A W)
    {b : ℤ} {H : ℕ}
    (hleftInt : ∀ p ∈ P, p.1 ∈ Finset.Icc b (b + H))
    (hlag : ∀ p ∈ P, (H : ℤ) < p.2 - p.1)
    (hinjL : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) ↑P)
    (hinjR : Set.InjOn (Prod.snd : ℤ × ℤ → ℤ) ↑P) :
    P.card ^ 2 ≤ H + W := by
  have hmem : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧
      p.2 - p.1 ≤ W := fun p hp =>
    mem_shortPairs.mp (hP hp)
  have hmaps : ∀ pq ∈ P ×ˢ P,
      pq.2.2 - pq.1.1 ∈ Finset.Icc 1 ((H : ℤ) + W) := by
    intro pq hpq
    rw [Finset.mem_product] at hpq
    have hp := hmem pq.1 hpq.1
    have hq := hmem pq.2 hpq.2
    have hpleft := Finset.mem_Icc.mp (hleftInt pq.1 hpq.1)
    have hqleft := Finset.mem_Icc.mp (hleftInt pq.2 hpq.2)
    have hqlag := hlag pq.2 hpq.2
    rw [Finset.mem_Icc]
    constructor <;> omega
  have hinj : Set.InjOn (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => pq.2.2 - pq.1.1)
      ↑(P ×ˢ P) := by
    intro pq hpq pq' hpq' h
    rw [Finset.mem_coe, Finset.mem_product] at hpq hpq'
    have hp := hmem pq.1 hpq.1
    have hq := hmem pq.2 hpq.2
    have hp' := hmem pq'.1 hpq'.1
    have hq' := hmem pq'.2 hpq'.2
    have hpleft := Finset.mem_Icc.mp (hleftInt pq.1 hpq.1)
    have hqleft := Finset.mem_Icc.mp (hleftInt pq.2 hpq.2)
    have hqlag := hlag pq.2 hpq.2
    have hown := owner_unique hA hp.1 hq.2.1 hp'.1 hq'.2.1 h (by omega)
    have hleft : pq.1 = pq'.1 :=
      hinjL (Finset.mem_coe.mpr hpq.1) (Finset.mem_coe.mpr hpq'.1) hown.1
    have hright : pq.2 = pq'.2 :=
      hinjR (Finset.mem_coe.mpr hpq.2) (Finset.mem_coe.mpr hpq'.2) hown.2
    exact Prod.ext hleft hright
  have hle := Finset.card_le_card_of_injOn
    (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => pq.2.2 - pq.1.1) hmaps hinj
  rw [Finset.card_product] at hle
  have hIcc : (Finset.Icc (1 : ℤ) ((H : ℤ) + W)).card = H + W := by
    rw [Int.card_Icc]
    have : (H : ℤ) + W + 1 - 1 = ((H + W : ℕ) : ℤ) := by
      simp only [Nat.cast_add]; omega
    rw [this, Int.toNat_natCast]
  rw [pow_two]
  omega

/-! ## Far/near argmax owners and the joint demand dichotomy -/

/-- Owners at least `r` below their lag's argmax multiplicity cap:
`μ_S(p) + r ≤ M_{lag p}`.  Each such owner pays at least `r` of
location gap against the per-lag budget. -/
def farArgmaxPairs (A S M : Finset ℤ) (W r : ℕ) : Finset (ℤ × ℤ) :=
  (middlePairs A M W).filter fun p =>
    anchorMultiplicity S W p.1 p.2 + r ≤ maxMult S W (p.2 - p.1)

/-- Near-argmax owners: location gap `< r`.  For `r = 1` these are
exactly the owners sitting at an argmax location for their lag
(`μ_S(p) = M_{lag p}`, using `anchorMultiplicity_le_maxMult`).
These are the owners that would have to cluster at argmaxima for
the per-lag budget to be tight. -/
def nearArgmaxPairs (A S M : Finset ℤ) (W r : ℕ) : Finset (ℤ × ℤ) :=
  (middlePairs A M W).filter fun p =>
    ¬ anchorMultiplicity S W p.1 p.2 + r ≤ maxMult S W (p.2 - p.1)

theorem far_add_near_card (A S M : Finset ℤ) (W r : ℕ) :
    (farArgmaxPairs A S M W r).card
      + (nearArgmaxPairs A S M W r).card
      = (middlePairs A M W).card :=
  Finset.card_filter_add_card_filter_not _

/-- **Far owners pay location gap.** `J_mid + r * |far| ≤ B`:
the per-lag budget overcharges by at least `r` for every owner
sitting at least `r` below its lag's argmax multiplicity.  This is
an owner-map-dependent sharpening of `middleCount_le_sharpBudget`;
turning it into an a priori budget requires bounding `|far|` from
below, equivalently `|near|` from above — the clustered-argmaxima
cap above. -/
theorem middleCount_add_mul_far_le_sharpBudget {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W r : ℕ) :
    middleCount A S M W + r * (farArgmaxPairs A S M W r).card
      ≤ sharpBudget S L R W := by
  have hcap : ∀ p ∈ middlePairs A M W,
      anchorMultiplicity S W p.1 p.2
        + (if anchorMultiplicity S W p.1 p.2 + r
            ≤ maxMult S W (p.2 - p.1) then r else 0)
        ≤ maxMult S W (p.2 - p.1) := by
    intro p _
    split_ifs with h
    · omega
    · simpa using anchorMultiplicity_le_maxMult S W p.1 p.2
  have hsum := middleSum_le_capBudget hA hL hR hLM hRM W
    (fun p => anchorMultiplicity S W p.1 p.2
      + (if anchorMultiplicity S W p.1 p.2 + r
          ≤ maxMult S W (p.2 - p.1) then r else 0))
    (maxMult S W) hcap
  have hsplit : (∑ p ∈ middlePairs A M W,
        (anchorMultiplicity S W p.1 p.2
          + (if anchorMultiplicity S W p.1 p.2 + r
              ≤ maxMult S W (p.2 - p.1) then r else 0)))
      = middleCount A S M W
        + r * (farArgmaxPairs A S M W r).card := by
    rw [Finset.sum_add_distrib]
    congr 1
    rw [farArgmaxPairs, ← Finset.sum_filter]
    simp [Finset.sum_const, mul_comm]
  rw [hsplit] at hsum
  exact hsum

/-- Owner-map budget: the per-lag budget minus the far owners'
location-gap payment.  Depends on the owner map (through `far`),
unlike `sharpBudget`; the dichotomy below is the a priori form. -/
def ownerBudget (A S M L R : Finset ℤ) (W r : ℕ) : ℕ :=
  sharpBudget S L R W - r * (farArgmaxPairs A S M W r).card

theorem middleCount_le_ownerBudget {A L R M S : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (W r : ℕ) :
    middleCount A S M W ≤ ownerBudget A S M L R W r := by
  have h := middleCount_add_mul_far_le_sharpBudget (S := S)
    hA hL hR hLM hRM W r
  unfold ownerBudget
  omega

theorem ownerBudget_le_sharpBudget (A S M L R : Finset ℤ) (W r : ℕ) :
    ownerBudget A S M L R W r ≤ sharpBudget S L R W :=
  Nat.sub_le _ _

/-- **Joint demand dichotomy (clustered argmaxima).** Suppose the
near-argmax owners (location gap `< r`) have distinct left
endpoints clustered in `[b, b+H]`, with a separated cluster
`C ⊆ A ∩ [a, a+D]`, `a + D < b`, below.  Then any demand
`Dmd ≤ J_mid` and owner count `K ≤ |middlePairs|` satisfy

  `|C| * (Dmd + r * K) ≤ |C| * B + r * (D + H + 1)`.

Reading: beating the per-lag budget jointly in demand and owner
count forces near-argmax owners to be unclustered or to share left
endpoints — clustered argmaxima are charged against the internal
lag capacity `D + H + 1` of the separated cluster.  Whether the
hypotheses hold at profile scale is the open/computational
content; exact computation finds near-argmax owners few but
endpoint-sharing, with the cap vacuous at searched scales
(`OWNER-CAP.md`).  No demand excess is claimed. -/
theorem joint_demand_dichotomy {A L R M S C : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M) (hC : C ⊆ A)
    (W r : ℕ) {a b : ℤ} {D H : ℕ}
    (hCint : C ⊆ Finset.Icc a (a + D))
    (hsep : a + (D : ℤ) < b)
    (hnearInt : ∀ p ∈ nearArgmaxPairs A S M W r,
      p.1 ∈ Finset.Icc b (b + H))
    (hinj : Set.InjOn (Prod.fst : ℤ × ℤ → ℤ) ↑(nearArgmaxPairs A S M W r))
    {Dmd K : ℕ}
    (hDmd : Dmd ≤ middleCount A S M W)
    (hK : K ≤ (middlePairs A M W).card) :
    C.card * (Dmd + r * K)
      ≤ C.card * sharpBudget S L R W + r * (D + H + 1) := by
  have hnearA : ∀ p ∈ nearArgmaxPairs A S M W r, p.1 ∈ A := by
    intro p hp
    rw [nearArgmaxPairs, Finset.mem_filter] at hp
    exact (mem_middlePairs.mp hp.1).1
  have hcap := clustered_owner_cap hA hC hCint hsep hnearA hnearInt hinj
  have hfar := middleCount_add_mul_far_le_sharpBudget (S := S)
    hA hL hR hLM hRM W r
  have hcard := far_add_near_card A S M W r
  -- Dmd + r * K ≤ B + r * |near|, then multiply by |C|.
  have h1 : Dmd + r * K
      ≤ sharpBudget S L R W + r * (nearArgmaxPairs A S M W r).card := by
    have h2 : r * K ≤ r * (farArgmaxPairs A S M W r).card
        + r * (nearArgmaxPairs A S M W r).card := by
      rw [← Nat.mul_add, hcard]
      exact Nat.mul_le_mul_left r hK
    omega
  calc C.card * (Dmd + r * K)
      ≤ C.card * (sharpBudget S L R W
          + r * (nearArgmaxPairs A S M W r).card) :=
        Nat.mul_le_mul_left C.card h1
    _ = C.card * sharpBudget S L R W
          + r * (C.card * (nearArgmaxPairs A S M W r).card) := by
        rw [Nat.mul_add, mul_left_comm]
    _ ≤ C.card * sharpBudget S L R W + r * (D + H + 1) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left r hcap) _

#print axioms crossCap
#print axioms clustered_owner_cap
#print axioms matching_owner_cap
#print axioms middleCount_add_mul_far_le_sharpBudget
#print axioms middleCount_le_ownerBudget
#print axioms joint_demand_dichotomy

end Joint2OwnerCap
