/-
  Erdős #30 — Joint 2 middle budget: short distances spendable once
  (research, internal; NO ε, NO δ, NO coefficient for #30 claimed).

  Context (inputs, not re-proved here): PR #28 pins the two-joint spec
  with profile deviation `P` and normalized defect `d` as independent
  interfaces; Joint 1 (approaching the ceiling forces `P, d → 0`) and
  Joint 2 (no sequence saturates both) are both OPEN there.  PR #24
  (C-ALIGN) leaves the scale-selection lemma; PR #26 kills it without a
  width hypothesis (`c(W) = O(1/log W)`, `W = D/m²`); PR #29 prices
  width at the square rate `Ω(m²/(log W)²)` for a dyadic shell, with
  the cross-term lemma (candidate `c·m²/log(2+W)`) open.

  This file attacks the Joint-2 side at finite level.  The mechanism
  is owner uniqueness: in a Sidon set every positive distance is
  realized by at most one pair, so a short distance spent by an
  endpoint-internal pair cannot be spent again by a middle-touching
  pair.  Proved here, unconditionally, for a Sidon `A` (difference
  form, as in PR #24 `BulkTouch.lean`, whose finite core is adapted
  below with attribution — that PR is not merged, so the core is
  restated rather than imported):

  1. `middle_budget_le` / `middle_budget_eq_add_slack`: for pairwise
     disjoint `L, R, M ⊆ A` and threshold `H`,
       |Δ⁺(L) ∩ [1,H]| + |Δ⁺(R) ∩ [1,H]|
         + #{middle-touching pairs with difference ≤ H} + slack = H,
     where `slack` is the exact count of unspent short distances
     (missing lags plus any `L`–`R` cross lags ≤ H).  Each short
     distance is spent at most once across the three classes.

  2. `shortfall_ge_excess` (finite Joint-2 dichotomy): if a profile
     argument demands endpoint spend `≥ E` and middle pairs `≥ Q`
     with `E + Q ≥ H + Δ`, then the total shortfall
     `(E - endpoint spend) + (Q - middle pairs) ≥ Δ`.  Saturation of
     both demands is impossible exactly when the demands exceed the
     budget `H`; the excess must be paid as shortfall on at least one
     side.  This is CONDITIONAL on the demands `E, Q`: proving that
     the forced profile (Joint 1) supplies demands with
     `E + Q - H ≥ δ·H` for a fixed `δ > 0` is precisely the open
     Joint-2 content.  No such `δ` is claimed here.

  3. `sum_choose_le_of_diam_le` (block form / width pricing): pairwise
     disjoint subclusters of `A`, each of diameter `≤ H`, satisfy
     `Σᵢ C(|Sᵢ|, 2) ≤ H`.  Applied to endpoint clusters plus middle
     windows this is the same spend-once budget with middle-internal
     pairs counted by exact capacity `C(n,2)`.

  4. `width_priced_partition`: an `m`-point cluster partitioned into
     `K` subclusters of diameter `≤ H` satisfies `m² ≤ K·(2H + m)`.
     Width is therefore priced: at scale `H` the number of windows
     needed is at least `m²/(2H + m)`.  Label warning: this is the
     diameter/window price, NOT the C-ALIGN deficit of PR #24/#26/#29
     (prefix tail minus whole-atom shell); it does not revive uniform
     scale selection and gives no `c(W)m²` deficit.  The cross-term
     lemma remains open.

  ML/OWN = JCO remains one open gate; container not dispensed.
  Conditional/spec-level internal research, not submission-ready.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

namespace Joint2Middle

/-- Sidon in difference form (same as PR #24 `BulkTouch.IsSidonDiff`). -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = b ∧ c = d)

/-- Positive differences realised inside `S`. -/
def posDiffs (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1

/-- Short positive differences of `S` at threshold `H`: `Δ⁺(S) ∩ [1, H]`. -/
def shortDiffs (S : Finset ℤ) (H : ℕ) : Finset ℤ :=
  (posDiffs S).filter fun u => u ≤ H

/-- Middle-touching short pairs: pairs `x < y` in `A` with `y - x ≤ H`
and at least one endpoint in the middle `M`. -/
def middlePairs (A M : Finset ℤ) (H : ℕ) : Finset (ℤ × ℤ) :=
  ((A ×ˢ A).filter fun p =>
    p.1 < p.2 ∧ p.2 - p.1 ≤ H ∧ (p.1 ∈ M ∨ p.2 ∈ M))

/-- Differences realised by middle-touching short pairs. -/
def middleDiffs (A M : Finset ℤ) (H : ℕ) : Finset ℤ :=
  (middlePairs A M H).image fun p => p.2 - p.1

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
(adapted from PR #24). -/
theorem owner_unique {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (h : y - x = y' - x') (hpos : 0 < y - x) :
    x = x' ∧ y = y' := by
  rcases hA y hy x hx y' hy' x' hx' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2, h1⟩
  · omega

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
  rw [Finset.mem_coe, middlePairs, Finset.mem_filter, Finset.mem_product]
    at hp hq
  have h := owner_unique hA hp.1.1 hp.1.2 hq.1.1 hq.1.2 hpq (by omega)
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
  rw [middlePairs, Finset.mem_filter, Finset.mem_product] at hp
  have h := owner_unique hA (hS hx) (hS hy) hp.1.1 hp.1.2
    (by omega) (by omega)
  -- The owner pair is simultaneously inside `S` and touching `M`.
  rcases hp.2.2.2 with hpM | hpM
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
  rw [middlePairs, Finset.mem_filter, Finset.mem_product] at hp
  rw [Finset.mem_Icc]
  omega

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
theorem shortfall_ge_excess {A L R M : Finset ℤ} {H : ℕ}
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

#print axioms middle_budget_le
#print axioms middle_budget_eq_add_slack
#print axioms shortfall_ge_excess
#print axioms sum_choose_le_of_diam_le
#print axioms width_priced_partition

end Joint2Middle
