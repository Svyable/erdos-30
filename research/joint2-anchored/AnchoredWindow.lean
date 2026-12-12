/-
  Erdős #30 — Joint 2 anchored-window joint count
  (research, internal; NO ε, NO δ, NO coefficient for #30 claimed).

  Input (Sven, Dec 11 2026, written + replay, not re-proved here):
  at the endpoint-budget threshold a *formal* middle can fill every
  unspent short lag and still pass every translation-invariant
  quadratic test of those lag counts (exact threshold, 640 cases
  replayed).  That is a counterexample to the lag-count relaxation,
  not a Sidon construction: it drops where the pairs occur and which
  points they share.  Conclusion: stop tuning translation-invariant
  lag filters; test the joint count in windows anchored to the
  endpoints, where pair location and shared points are visible.

  This file pins that test at finite level.  For a Sidon `A`, an
  anchor set `S` (in the application: determined by the endpoint
  clusters, e.g. `anchorsOf L R W = L ∪ {r - W | r ∈ R}`) and width
  `W`, the anchored joint count is

      J(A, S, W) = Σ_{s ∈ S} C(|A ∩ [s, s+W]|, 2).

  Proved here, unconditionally:

  1. `anchoredCount_le`: `J(A, S, W) ≤ |S| · W` (each anchored window
     has diameter `W`, so its internal pairs spend distinct lags in
     `[1, W]`, exact capacity `C(n, 2) ≤ W`).
  2. `anchoredCount_eq_sum_pairs`: `J` is the sum over short pairs
     `{x, y} ⊆ A`, `y - x ≤ W`, of the anchor multiplicity
     `μ_S(x, y) = #{s ∈ S : s ≤ x ∧ y ≤ s + W}`.  The multiplicity
     depends on the pair's *location* `x`, not only its lag `y - x`;
     this is exactly the information the formal-middle relaxation
     drops.  (Sliding `S` over all translates would make `μ` a
     function of the lag alone — the translation-invariant case.)
  3. `lagMultiset_not_determine_anchoredCount`: no function of the
     lag multiset computes `J`.  Witness: the homometric Sidon pair
     `{0,1,4,10,12,17}` and `{0,1,8,11,13,17}` have identical lag
     multisets but anchored counts `3 ≠ 2` at `S = {0, 13}`, `W = 4`
     (anchors at the two endpoints: `0` and `17 - 4`).  Every
     translation-invariant test of lag counts — quadratic or not —
     is a function of the lag multiset, hence is blind to `J`.
  4. `exists_window_lt_of_demand_gt`: finite anchored dichotomy.
     If profile demands `m s` on anchored-window occupancy satisfy
     `Σ_{s ∈ S} C(m s, 2) > |S| · W`, some anchored window has
     occupancy `< m s`: the demand excess is paid as anchored
     shortfall.  Conditional on the demands; supplying demands with
     excess from the forced profile (Joint 1) is the open Joint-2
     content, exactly as in PR #30.  No excess is claimed here, and
     computation (`anchored_check.py`) shows the naive budget
     `|S| · W` is loose at the standard scales — anchor/width choice
     is part of the search, recorded in `ANCHORED-WINDOW.md`.

  Sidon finite core adapted from PR #30 `MiddleBudget.lean`
  (stacked branch), restated rather than imported.
  Conditional/spec-level internal research, not submission-ready.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

namespace Joint2Anchored

/-- Sidon in difference form (same as PR #30 `Joint2Middle.IsSidonDiff`). -/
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

/-- The anchored window `[s, s + W]` intersected with `A`. -/
def window (A : Finset ℤ) (s : ℤ) (W : ℕ) : Finset ℤ :=
  A.filter fun x => s ≤ x ∧ x ≤ s + W

/-- Anchored joint count `J(A, S, W) = Σ_{s ∈ S} C(|A ∩ [s, s+W]|, 2)`. -/
def anchoredCount (A S : Finset ℤ) (W : ℕ) : ℕ :=
  ∑ s ∈ S, (window A s W).card.choose 2

/-- Anchor multiplicity of a pair `{x, y}`: how many anchored windows
contain both points.  Depends on location `x`, not only lag `y - x`. -/
def anchorMultiplicity (S : Finset ℤ) (W : ℕ) (x y : ℤ) : ℕ :=
  (S.filter fun s => s ≤ x ∧ y ≤ s + W).card

/-- Endpoint-determined anchor set: left cluster points anchor windows
to the right, right cluster points anchor windows ending at them. -/
def anchorsOf (L R : Finset ℤ) (W : ℕ) : Finset ℤ :=
  L ∪ R.image fun r => r - W

/-- Lag multiset of `A`: all positive differences with multiplicity.
Every translation-invariant test of lag counts factors through this. -/
def lagMultiset (A : Finset ℤ) : Multiset ℤ :=
  (pairs A).val.map fun p => p.2 - p.1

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
(adapted from PR #30). -/
theorem owner_unique {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (h : y - x = y' - x') (hpos : 0 < y - x) :
    x = x' ∧ y = y' := by
  rcases hA y hy x hx y' hy' x' hx' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2, h1⟩
  · omega

/-- Exact internal capacity `|Δ⁺(S)| = C(|S|, 2)` (adapted from PR #30). -/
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
        by_cases hshort : p.2 - p.1 ≤ (W : ℤ)
        · rw [if_pos hshort, anchorMultiplicity, ← Finset.sum_boole]
        · rw [if_neg hshort]
          apply Finset.sum_eq_zero
          intro s _
          rw [if_neg]
          rintro ⟨hsx, hys⟩
          apply hshort
          omega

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

#print axioms anchoredCount_le
#print axioms anchoredCount_eq_sum_pairs
#print axioms exists_window_lt_of_demand_gt
#print axioms lagMultiset_not_determine_anchoredCount

end Joint2Anchored
