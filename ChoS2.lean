/-
  Erdős Problem #30 — Carter–Hunter–O'Bryant §2 hand-verifiable bound.

  PINNED STATEMENT (Svyable-only variant — NOT the formal-conjectures variant):
  ```
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99529 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C
  ```
  where `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)`.

  This is the hand-verifiable §2 bound of Carter–Hunter–O'Bryant,
  "On the Diameter of Finite Sidon Sets" (arXiv:2310.20032, Acta Math. Hungar.
  175 (2025), 108–126), Theorem 2.1: `diam(𝒜) ≥ k² − 1.99058·k^{3/2} − O(k)`,
  converted via Prop. 1.3 (coefficient `b/2 = 1.99058/2 = 0.99529`).
  It is a genuine new record (beats O'Bryant 0.99703) but does NOT close the
  formal-conjectures variant `carter_hunter_obryant` (0.98183), which needs
  the computer-assisted §3 (40,964 LPs) and is out of scope here.
  Do NOT claim the fc variant from this file.

  PROOF ROADMAP (all steps proved from scratch in this file, zero sorry):
  1. Window-count API: `Aᵢ⁽ᵀ⁾ = |𝒜 ∩ [i−T, i)|`, end-monotonicity,
     interval-difference identities.
  2. ETSSE (Thm 1.1, imported in the paper from O'Bryant 2022 — proved here
     from scratch): `(d+T) * (T*(T+k−1) − (2S+V)) = k²T²`.
  3. Finitary Corollary 1.2: a lower bound `V ≥ v·k^{5/2} − C₂k²` converts
     to `diam ≥ k² − (τ + 1/τ − v/τ²)·k^{3/2} − O(k)`.
  4. §2 bounds (1) and (2): two windows, two levels, cutoffs `w₁, w₂`,
     parameters `τ = 1.07950, α₁ = 0.72720, α₂ = 1.31609, c = 0.86838`.
  5. Linear dichotomy finish + finitary Prop. 1.3 inversion to `h(N)`.

  Toolchain: leanprover/lean4:v4.35.0-rc2, Mathlib v4.35.0-rc2.
  Status: work in progress on branch `research/farm-30-cho-s2`.
-/
module

public import Erdos30
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Finset

namespace Erdos30

/-! ### Window counts -/

/-- The window count `Aᵢ⁽ᵀ⁾ = |𝒜 ∩ [i−T, i)|` from CHO Thm 1.1. -/
noncomputable def winCount (A : Finset ℤ) (T : ℕ) (i : ℤ) : ℕ :=
  ((Finset.Ico (i - T) i).filter (· ∈ A)).card

/-- The diameter of a finite set of integers, `max − min`. -/
noncomputable def diamInt (A : Finset ℤ) (hA : A.Nonempty) : ℤ :=
  A.max' hA - A.min' hA

/-- The set of positive differences of `A`, as ordered pairs `(x, y)` with `x < y`. -/
def diffPairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

/-- `s_r` = number of pairs of `A` with difference exactly `r`. -/
noncomputable def diffCount (A : Finset ℤ) (r : ℤ) : ℕ :=
  (diffPairs A |>.filter fun p => p.2 - p.1 = r).card

/-- `S(𝒜, T) = Σ_{r=1, r ∉ 𝒜−𝒜}^{T−1} (T − r)` from CHO Thm 1.1, as a real. -/
noncomputable def slackS (A : Finset ℤ) (T : ℕ) : ℝ :=
  ∑ r ∈ Finset.Ico (1 : ℤ) T,
    if diffCount A r = 0 then ((T : ℝ) - (r : ℝ)) else 0

/-- `V(𝒜, T) = Σ_{i=min+1}^{T+max} (Aᵢ⁽ᵀ⁾ − kT/(T+diam))²` from CHO Thm 1.1.
Here `min = 0` and `max = d` (the set is assumed shifted so `0 ∈ A ⊆ [0, d]`). -/
noncomputable def varV (A : Finset ℤ) (T : ℕ) (d : ℤ) : ℝ :=
  let k : ℝ := A.card
  let mean : ℝ := k * T / (T + d)
  ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), ((winCount A T i : ℝ) - mean) ^ 2

/-! ### Basic window-count lemmas -/

variable {A : Finset ℤ} {T : ℕ}

/-- The window count at `i + 1` differs from that at `i` by the indicator of
`i ∈ A` minus the indicator of `i − T ∈ A`. -/
lemma winCount_succ (A : Finset ℤ) (T : ℕ) (hT : 0 < T) (i : ℤ) :
    (winCount A T (i + 1) : ℤ) = (winCount A T i : ℤ)
      + (if i ∈ A then 1 else 0) - (if i - (T : ℤ) ∈ A then 1 else 0) := by
  have h1 : Finset.Ico (i + 1 - (T : ℤ)) (i + 1)
      = insert i (Finset.Ico (i + 1 - (T : ℤ)) i) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have h2 : Finset.Ico (i - (T : ℤ)) i
      = insert (i - (T : ℤ)) (Finset.Ico (i + 1 - (T : ℤ)) i) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot1 : i ∉ (Finset.Ico (i + 1 - (T : ℤ)) i).filter (· ∈ A) := by
    intro h
    rw [Finset.mem_filter, Finset.mem_Ico] at h
    exact absurd h.1.2 (lt_irrefl i)
  have hnot2 : i - (T : ℤ) ∉ (Finset.Ico (i + 1 - (T : ℤ)) i).filter (· ∈ A) := by
    intro h
    rw [Finset.mem_filter, Finset.mem_Ico] at h
    exact absurd h.1.1 (by omega)
  have hcard1 : ((Finset.Ico (i + 1 - (T : ℤ)) (i + 1)).filter (· ∈ A)).card
      = ((Finset.Ico (i + 1 - (T : ℤ)) i).filter (· ∈ A)).card
        + (if i ∈ A then 1 else 0) := by
    rw [h1, Finset.filter_insert]
    split_ifs with hi
    · rw [Finset.card_insert_of_notMem hnot1]
    · simp
  have hcard2 : ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A)).card
      = ((Finset.Ico (i + 1 - (T : ℤ)) i).filter (· ∈ A)).card
        + (if i - (T : ℤ) ∈ A then 1 else 0) := by
    rw [h2, Finset.filter_insert]
    split_ifs with hi
    · rw [Finset.card_insert_of_notMem hnot2]
    · simp
  have e1 : ((Finset.Ico (i + 1 - (T : ℤ)) (i + 1)).filter (· ∈ A)).card
      = winCount A T (i + 1) := rfl
  have e2 : ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A)).card = winCount A T i := rfl
  rw [← e1, ← e2, hcard1, hcard2]
  push_cast
  omega

/-- On `[0, T)`, the window count is nondecreasing (the window only gains
elements, since `i − T < 0 ≤ min 𝒜`). -/
lemma winCount_mono_left (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) {i : ℤ} (hiT : i < T) :
    winCount A T i ≤ winCount A T (i + 1) := by
  have h := winCount_succ A T hT i
  have hnot : i - (T : ℤ) ∉ A := by
    intro hmem
    have := hA0 _ hmem
    omega
  have hle : (winCount A T i : ℤ) ≤ (winCount A T (i + 1) : ℤ) := by
    rw [h]
    simp only [hnot, ite_false, sub_zero]
    split_ifs <;> omega
  exact_mod_cast hle

/-- On `(d, d + T)`, the window count is nonincreasing (the window only loses
elements, since `i > max 𝒜`). Note `i = d` is excluded: the window at `d + 1`
gains the element `d` itself. -/
lemma winCount_antimono_right (A : Finset ℤ) (T : ℕ) (hT : 0 < T) (d : ℤ)
    (hAd : ∀ a ∈ A, a ≤ d) {i : ℤ} (hid : d < i) :
    winCount A T (i + 1) ≤ winCount A T i := by
  have h := winCount_succ A T hT i
  have hnot : i ∉ A := by
    intro hmem
    have := hAd _ hmem
    omega
  simp only [hnot, ite_false] at h
  have : (winCount A T (i + 1) : ℤ) ≤ (winCount A T i : ℤ) := by
    rw [h]
    simp only [add_zero]
    split_ifs <;> omega
  exact_mod_cast this

/-! ### The two double counts behind ETSSE -/

/-- The window count counts the elements of `A` in the window `[i−T, i)`. -/
lemma winCount_eq_card_filter (A : Finset ℤ) (T : ℕ) (i : ℤ) :
    winCount A T i = (A.filter (· ∈ Finset.Ico (i - (T : ℤ)) i)).card := by
  unfold winCount
  rw [Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_comm A (Finset.Ico (i - (T : ℤ)) i)]

/-- The window count as a sum of indicators over `A`. -/
lemma winCount_eq_sum_indicator (A : Finset ℤ) (T : ℕ) (i : ℤ) :
    (winCount A T i : ℝ)
      = ∑ a ∈ A, (if a ∈ Finset.Ico (i - (T : ℤ)) i then (1 : ℝ) else 0) := by
  have h : winCount A T i
      = ∑ a ∈ A, (if a ∈ Finset.Ico (i - (T : ℤ)) i then 1 else 0) := by
    rw [winCount_eq_card_filter, Finset.card_filter]
  exact_mod_cast h

/-- The sum of the window counts over `i ∈ [1, d + T]` is `k * T`: each element
of `A` is counted in exactly the `T` windows `[i−T, i)` with `i ∈ (a, a+T]`. -/
lemma sum_winCount (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d) :
    (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ)) = A.card * T := by
  calc (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ))
      = ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), ∑ a ∈ A,
          (if a ∈ Finset.Ico (i - (T : ℤ)) i then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun i _ => winCount_eq_sum_indicator A T i
    _ = ∑ a ∈ A, ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
          (if a ∈ Finset.Ico (i - (T : ℤ)) i then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ a ∈ A, (T : ℝ) := by
        apply Finset.sum_congr rfl
        intro a ha
        have ha0 := hA0 a ha
        have had := hAd a ha
        have hset : (Finset.Ico (1 : ℤ) (d + T + 1)).filter
              (fun i => a ∈ Finset.Ico (i - (T : ℤ)) i)
            = Finset.Ico (a + 1) (a + T + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact ⟨by omega, by omega⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        rw [Finset.sum_boole, hset, Int.card_Ico]
        simp
    _ = A.card * T := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- `2 * C(n, 2) = n * (n − 1)`. -/
lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

/-- `2 * C(w, 2) = w * (w − 1)` for the window count, via the pairs in the window. -/
lemma two_mul_card_winPairs (A : Finset ℤ) (T : ℕ) (i : ℤ) :
    2 * (diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card
      = winCount A T i * (winCount A T i - 1) := by
  show 2 * (#{x ∈ (Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A) ×ˢ
        (Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A) | x.1 < x.2})
      = winCount A T i * (winCount A T i - 1)
  rw [Finset.card_product_filter_lt, two_mul_choose_two]
  rfl

/-- The same identity over `ℝ`. -/
lemma two_mul_card_winPairs_real (A : Finset ℤ) (T : ℕ) (i : ℤ) :
    2 * ((diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ)
      = (winCount A T i : ℝ) * ((winCount A T i : ℝ) - 1) := by
  have h := two_mul_card_winPairs A T i
  have h2 : (2 * (diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ)
      = ((winCount A T i * (winCount A T i - 1) : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [h2]
  by_cases hw : winCount A T i = 0
  · simp [hw]
  · have hw1 : 1 ≤ winCount A T i := Nat.one_le_iff_ne_zero.mpr hw
    rw [Nat.cast_mul, Nat.cast_sub hw1]
    push_cast
    ring

/-- Summing the window-pair counts over `i`: each pair `(x, y)` with `x < y`
is counted for exactly the `i` with `y < i ≤ x + T`, i.e. `(x + T − y)` values. -/
lemma sum_winPairs (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d) :
    (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
        ((diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ))
      = ∑ p ∈ diffPairs A, ((p.1 + (T : ℤ) - p.2).toNat : ℝ) := by
  have step1 : ∀ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
      ((diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ)
        = ∑ p ∈ diffPairs A, (if p.2 < i ∧ i ≤ p.1 + (T : ℤ) then (1 : ℝ) else 0) := by
    intro i _
    have hset : diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))
        = (diffPairs A).filter (fun p => p.2 < i ∧ i ≤ p.1 + (T : ℤ)) := by
      ext p
      simp only [diffPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      constructor
      · intro h
        have h1 : i - (T : ℤ) ≤ p.1 := h.1.1.1.1
        have h2 : p.1 < i := h.1.1.1.2
        have h3 : p.1 ∈ A := h.1.1.2
        have h4 : i - (T : ℤ) ≤ p.2 := h.1.2.1.1
        have h5 : p.2 < i := h.1.2.1.2
        have h6 : p.2 ∈ A := h.1.2.2
        have h7 : p.1 < p.2 := h.2
        have hle : i ≤ p.1 + (T : ℤ) := by omega
        exact ⟨⟨⟨h3, h6⟩, h7⟩, h5, hle⟩
      · intro h
        have h1 : p.1 ∈ A := h.1.1.1
        have h2 : p.2 ∈ A := h.1.1.2
        have h3 : p.1 < p.2 := h.1.2
        have h4 : p.2 < i := h.2.1
        have h5 : i ≤ p.1 + (T : ℤ) := h.2.2
        have ha : i - (T : ℤ) ≤ p.1 := by omega
        have hb : p.1 < i := by omega
        have hc : i - (T : ℤ) ≤ p.2 := by omega
        exact ⟨⟨⟨⟨ha, hb⟩, h1⟩, ⟨⟨hc, h4⟩, h2⟩⟩, h3⟩
    rw [Finset.sum_boole, hset]
  calc (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
          ((diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ))
      = ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), ∑ p ∈ diffPairs A,
          (if p.2 < i ∧ i ≤ p.1 + (T : ℤ) then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl step1
    _ = ∑ p ∈ diffPairs A, ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
          (if p.2 < i ∧ i ≤ p.1 + (T : ℤ) then (1 : ℝ) else 0) :=
        Finset.sum_comm
    _ = ∑ p ∈ diffPairs A, ((p.1 + (T : ℤ) - p.2).toNat : ℝ) := by
        apply Finset.sum_congr rfl
        intro p hp
        have hpA : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
          have := hp
          simp only [diffPairs, Finset.mem_filter, Finset.mem_product] at this
          exact ⟨this.1.1, this.1.2, this.2⟩
        have hp0 : 0 ≤ p.1 := hA0 p.1 hpA.1
        have hpd : p.2 ≤ d := hAd p.2 hpA.2.1
        have hset : (Finset.Ico (1 : ℤ) (d + T + 1)).filter
              (fun i => p.2 < i ∧ i ≤ p.1 + (T : ℤ))
            = Finset.Ico (p.2 + 1) (p.1 + (T : ℤ) + 1) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_Ico]
          constructor
          · rintro ⟨⟨h1, h2⟩, h3, h4⟩
            exact ⟨by omega, by omega⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
        rw [Finset.sum_boole, hset, Int.card_Ico]
        congr 1
        congr 1
        ring

/-- `(x.toNat : ℝ) = x` for `x ≥ 0`. -/
lemma toNat_cast_of_nonneg {x : ℤ} (hx : 0 ≤ x) : (x.toNat : ℝ) = (x : ℝ) := by
  have h := Int.toNat_of_nonneg hx
  exact_mod_cast h

/-- Grouping the pair contributions by difference: each pair `(x, y)` contributes
`T − (y − x)` (or `0` if `y − x ≥ T`). -/
lemma sum_diffPairs_toNat (A : Finset ℤ) (T : ℕ) :
    ∑ p ∈ diffPairs A, ((p.1 + (T : ℤ) - p.2).toNat : ℝ)
      = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (diffCount A r : ℝ) * ((T : ℝ) - (r : ℝ)) := by
  have h1 : ∀ p ∈ diffPairs A,
      ((p.1 + (T : ℤ) - p.2).toNat : ℝ)
        = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ),
            (if p.2 - p.1 = r then ((T : ℝ) - (r : ℝ)) else 0) := by
    intro p hp
    have hpA : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
      have := hp
      simp only [diffPairs, Finset.mem_filter, Finset.mem_product] at this
      exact ⟨this.1.1, this.1.2, this.2⟩
    have hge : (1 : ℤ) ≤ p.2 - p.1 := by omega
    by_cases hlt : p.2 - p.1 < (T : ℤ)
    · rw [Finset.sum_ite_eq, if_pos (Finset.mem_Ico.mpr ⟨hge, hlt⟩)]
      have hEq : p.1 + (T : ℤ) - p.2 = (T : ℤ) - (p.2 - p.1) := by ring
      rw [hEq, toNat_cast_of_nonneg (by omega : (0 : ℤ) ≤ (T : ℤ) - (p.2 - p.1))]
      simp only [Int.cast_sub, Int.cast_natCast]
    · rw [Finset.sum_ite_eq, if_neg (by
        rw [Finset.mem_Ico]
        intro h
        exact hlt h.2)]
      have hle : p.1 + (T : ℤ) - p.2 ≤ 0 := by omega
      rw [Int.toNat_of_nonpos hle]
      simp
  calc ∑ p ∈ diffPairs A, ((p.1 + (T : ℤ) - p.2).toNat : ℝ)
      = ∑ p ∈ diffPairs A, ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ),
          (if p.2 - p.1 = r then ((T : ℝ) - (r : ℝ)) else 0) :=
        Finset.sum_congr rfl h1
    _ = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ∑ p ∈ diffPairs A,
          (if p.2 - p.1 = r then ((T : ℝ) - (r : ℝ)) else 0) := Finset.sum_comm
    _ = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (diffCount A r : ℝ) * ((T : ℝ) - (r : ℝ)) := by
        apply Finset.sum_congr rfl
        intro r _
        have hfac : ∑ p ∈ diffPairs A, (if p.2 - p.1 = r then ((T : ℝ) - (r : ℝ)) else 0)
            = ((T : ℝ) - (r : ℝ))
              * ∑ p ∈ diffPairs A, (if p.2 - p.1 = r then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          by_cases hp : p.2 - p.1 = r <;> simp [hp]
        rw [hfac, Finset.sum_boole]
        unfold diffCount
        ring

/-- In a Sidon set, each positive difference occurs at most once. -/
lemma diffCount_le_one_of_sidon (A : Finset ℤ) (hSidon : IsSidon (A : Set ℤ))
    (r : ℤ) (_hr : 0 < r) : diffCount A r ≤ 1 := by
  unfold diffCount
  rw [Finset.card_le_one]
  intro p hp q hq
  simp only [Finset.mem_filter, diffPairs, Finset.mem_filter, Finset.mem_product] at hp hq
  obtain ⟨⟨⟨hp1, hp2⟩, hp3⟩, hpr⟩ := hp
  obtain ⟨⟨⟨hq1, hq2⟩, hq3⟩, hqr⟩ := hq
  have hsum : p.2 + q.1 = q.2 + p.1 := by omega
  have hsid := hSidon p.2 hp2 q.2 hq2 q.1 hq1 p.1 hp1 hsum
  rcases hsid with ⟨hA1, hA2⟩ | ⟨hB1, hB2⟩
  · exact Prod.ext hA2.symm hA1
  · exact absurd hB1 (ne_of_gt hp3)

/-- `∑_{r=1}^{T−1} (T − r) = T(T−1)/2`, by reflection `r ↦ T − r`. -/
lemma sum_Ico_sub (T : ℕ) :
    ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ((T : ℝ) - (r : ℝ))
      = (T : ℝ) * ((T : ℝ) - 1) / 2 := by
  have hreflect : ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ((T : ℝ) - (r : ℝ))
      = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (r : ℝ) := by
    refine Finset.sum_bij (fun r _ => (T : ℤ) - r) ?_ ?_ ?_ ?_
    · intro r hr
      rw [Finset.mem_Ico] at hr ⊢
      omega
    · intro r₁ _ r₂ _ h
      omega
    · intro r hr
      rw [Finset.mem_Ico] at hr
      exact ⟨(T : ℤ) - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro r _
      simp
  have hcard : ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ((T : ℝ) - (r : ℝ))
      + ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (r : ℝ)
      = ((T : ℝ) - 1) * (T : ℝ) := by
    have h1 : ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (((T : ℝ) - (r : ℝ)) + (r : ℝ))
        = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (T : ℝ) := by
      apply Finset.sum_congr rfl
      intro r _
      ring
    rw [← Finset.sum_add_distrib, h1, Finset.sum_const, Int.card_Ico, nsmul_eq_mul]
    by_cases hT : T = 0
    · subst hT
      simp
    · have htoNat : ((T : ℤ) - 1).toNat = T - 1 := by omega
      rw [htoNat, Nat.cast_sub (show 1 ≤ T by omega)]
      push_cast
      ring
  have h2 : 2 * ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ((T : ℝ) - (r : ℝ))
      = (T : ℝ) * ((T : ℝ) - 1) := by
    rw [← hreflect] at hcard
    linarith
  linarith

/-- The Sidon step of ETSSE (1b): `∑_r s_r (T − r) = T(T−1)/2 − S`, since
`s_r ∈ {0, 1}` and `S` is the sum of the missing `(T − r)` terms. -/
lemma sum_diffCount_eq (A : Finset ℤ) (T : ℕ) (hSidon : IsSidon (A : Set ℤ))
    (hT : 0 < T) :
    ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (diffCount A r : ℝ) * ((T : ℝ) - (r : ℝ))
      = (T : ℝ) * ((T : ℝ) - 1) / 2 - slackS A T := by
  have hfilter : ∑ r ∈ (Finset.Ico (1 : ℤ) (T : ℤ)).filter (fun r => diffCount A r = 0),
        ((T : ℝ) - (r : ℝ))
      = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ),
          (if diffCount A r = 0 then ((T : ℝ) - (r : ℝ)) else 0) :=
    Finset.sum_filter _ _
  have hsplit : ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), (diffCount A r : ℝ) * ((T : ℝ) - (r : ℝ))
      = ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ), ((T : ℝ) - (r : ℝ))
        - ∑ r ∈ Finset.Ico (1 : ℤ) (T : ℤ),
            (if diffCount A r = 0 then ((T : ℝ) - (r : ℝ)) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_Ico] at hr
    have hsr := diffCount_le_one_of_sidon A hSidon r (by omega : (0 : ℤ) < r)
    by_cases h0 : diffCount A r = 0
    · simp [h0]
    · have h1 : diffCount A r = 1 := by omega
      simp [h1]
  rw [hsplit, sum_Ico_sub, ← hfilter]
  congr 1

/-- The variance identity (1a): expanding `V = Σ (w − Ā)²` and using the two
double counts gives `V = T(T−1) − 2S + kT − k²T²/(d+T)`. -/
lemma varV_eq (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hSidon : IsSidon (A : Set ℤ)) (hT : 0 < T) (hd : 0 ≤ d) :
    varV A T d = (T : ℝ) * ((T : ℝ) - 1) - 2 * slackS A T + (A.card : ℝ) * T
      - (A.card : ℝ) ^ 2 * (T : ℝ) ^ 2 / ((d : ℝ) + T) := by
  have hV : varV A T d
      = ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
          ((winCount A T i : ℝ) - (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2 := rfl
  have hsum1 : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ)
      = (A.card : ℝ) * T := sum_winCount A T d hA0 hAd
  have hsum2 : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ) ^ 2
      = (T : ℝ) * ((T : ℝ) - 1) - 2 * slackS A T + (A.card : ℝ) * T := by
    have hA : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ) ^ 2
        = ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
            ((winCount A T i : ℝ) * ((winCount A T i : ℝ) - 1) + (winCount A T i : ℝ)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    have hB : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
          (winCount A T i : ℝ) * ((winCount A T i : ℝ) - 1)
        = (T : ℝ) * ((T : ℝ) - 1) - 2 * slackS A T := by
      have hC : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
            (winCount A T i : ℝ) * ((winCount A T i : ℝ) - 1)
          = 2 * ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
              ((diffPairs ((Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A))).card : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        exact (two_mul_card_winPairs_real A T i).symm
      rw [hC, sum_winPairs A T d hA0 hAd, sum_diffPairs_toNat A T,
        sum_diffCount_eq A T hSidon hT]
      ring
    rw [hA, Finset.sum_add_distrib, hB, hsum1]
  have hcard : ((Finset.Ico (1 : ℤ) (d + T + 1)).card : ℝ) = (d : ℝ) + (T : ℝ) := by
    rw [Int.card_Ico, show (d + (T : ℤ) + 1 - 1) = d + (T : ℤ) by ring,
      toNat_cast_of_nonneg (by omega : (0 : ℤ) ≤ d + (T : ℤ))]
    push_cast
    ring
  have hpos : (0 : ℝ) < (T : ℝ) + (d : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hne : ((T : ℝ) + (d : ℝ)) ≠ 0 := ne_of_gt hpos
  have hne' : ((d : ℝ) + (T : ℝ)) ≠ 0 := by rw [add_comm]; exact hne
  have hexp : ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
        ((winCount A T i : ℝ) - (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2
      = (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ) ^ 2)
        - 2 * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)))
          * (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ))
        + ((Finset.Ico (1 : ℤ) (d + T + 1)).card : ℝ)
          * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2 := by
    have hterm : ∀ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
        ((winCount A T i : ℝ) - (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2
          = (winCount A T i : ℝ) ^ 2
            - 2 * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)))
              * (winCount A T i : ℝ)
            + ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2 := by
      intro i _
      ring
    calc ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
            ((winCount A T i : ℝ) - (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2
          = ∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1),
              ((winCount A T i : ℝ) ^ 2
                - 2 * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)))
                  * (winCount A T i : ℝ)
                + ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2) :=
            Finset.sum_congr rfl hterm
        _ = (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ) ^ 2)
            - 2 * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)))
              * (∑ i ∈ Finset.Ico (1 : ℤ) (d + T + 1), (winCount A T i : ℝ))
            + ((Finset.Ico (1 : ℤ) (d + T + 1)).card : ℝ)
              * ((A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, nsmul_eq_mul]
  rw [hV, hexp, hsum1, hsum2, hcard]
  field_simp
  ring

/-- ETSSE (CHO Thm 1.1, proved here from scratch): the clean form
`(d + T) * (T * (T + k − 1) − (2S + V)) = k²T²`. -/
theorem etsse (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hSidon : IsSidon (A : Set ℤ)) (hT : 0 < T) (hd : 0 ≤ d) (_hk : 1 ≤ A.card) :
    ((d : ℝ) + T) * ((T : ℝ) * ((T : ℝ) + A.card - 1) - (2 * slackS A T + varV A T d))
      = (A.card : ℝ) ^ 2 * (T : ℝ) ^ 2 := by
  have hn : ((d : ℝ) + (T : ℝ)) ≠ 0 := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hpos : (0 : ℝ) < (d : ℝ) + (T : ℝ) := by linarith
    exact ne_of_gt hpos
  rw [varV_eq A T d hA0 hAd hSidon hT hd]
  field_simp
  ring

/-- The ETSSE factor is positive (since `(d+T) · factor = k²T² > 0`). -/
lemma etsse_pos (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hSidon : IsSidon (A : Set ℤ)) (hT : 0 < T) (hd : 0 ≤ d) (hk : 1 ≤ A.card) :
    0 < (T : ℝ) * ((T : ℝ) + A.card - 1) - (2 * slackS A T + varV A T d) := by
  have h := etsse A T d hA0 hAd hSidon hT hd hk
  have hn : (0 : ℝ) < (d : ℝ) + (T : ℝ) := by
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hkT : (0 : ℝ) < (A.card : ℝ) ^ 2 * (T : ℝ) ^ 2 := by
    have hk1 : (1 : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hk
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    positivity
  have hmul : (0 : ℝ) < ((d : ℝ) + T)
      * ((T : ℝ) * ((T : ℝ) + A.card - 1) - (2 * slackS A T + varV A T d)) := by
    rw [h]
    exact hkT
  exact pos_of_mul_pos_right hmul (le_of_lt hn)

/-- `S ≥ 0`: each term `(T − r)` is nonneg for `r < T`. -/
lemma slackS_nonneg (A : Finset ℤ) (T : ℕ) : 0 ≤ slackS A T := by
  unfold slackS
  apply Finset.sum_nonneg
  intro r hr
  rw [Finset.mem_Ico] at hr
  split_ifs with h
  · have hrT : (r : ℝ) < (T : ℝ) := by exact_mod_cast hr.2
    linarith
  · exact le_rfl

/-- Finitary Corollary 1.2 of CHO: a lower bound `V ≥ v·k^{5/2} − C₂k²`
converts (via ETSSE) to `diam ≥ k² − (τ + 1/τ − v/τ²)·k^{3/2} − C'·k`
with `C' = C₂/τ² + v(2Eτ+E²)/τ⁴ + E`, for any window `T` with
`τ·k^{3/2} ≤ T ≤ τ·k^{3/2} + E` (with `E ≥ 1`; `E = 1` is the `T = ⌈τk^{3/2}⌉`
case, `E = 2` the second-window case). Here `u = √k`, so `u³ = k^{3/2}` etc. -/
lemma cor12 (A : Finset ℤ) (T : ℕ) (d : ℤ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hSidon : IsSidon (A : Set ℤ)) (hT : 0 < T) (hd : 0 ≤ d) (hk : 1 ≤ A.card)
    (τ : ℝ) (hτ : 0 < τ) (v C₂ : ℝ) (hv : 0 ≤ v) (hC₂ : 0 ≤ C₂)
    (E : ℝ) (hE : 1 ≤ E)
    (hTlo : τ * (A.card : ℝ).sqrt ^ 3 ≤ (T : ℝ))
    (hThi : (T : ℝ) ≤ τ * (A.card : ℝ).sqrt ^ 3 + E)
    (hV : v * (A.card : ℝ).sqrt ^ 5 - C₂ * (A.card : ℝ).sqrt ^ 4 ≤ varV A T d) :
    (A.card : ℝ) ^ 2 - (τ + 1 / τ - v / τ ^ 2) * (A.card : ℝ).sqrt ^ 3
      - (C₂ / τ ^ 2 + v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * (A.card : ℝ)
      ≤ (d : ℝ) := by
  set k : ℝ := (A.card : ℝ) with hk_def
  set u : ℝ := k.sqrt with hu_def
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by rw [hk_def]; exact_mod_cast hk
  have hu0 : (0 : ℝ) ≤ u := Real.sqrt_nonneg _
  have hu1 : (1 : ℝ) ≤ u := by
    have h := Real.sqrt_le_sqrt hk1
    rwa [Real.sqrt_one] at h
  have hu0' : (0 : ℝ) < u := by linarith only [hu1]
  have hu2 : u ^ 2 = k := Real.sq_sqrt hk0
  have hu2ge : (1 : ℝ) ≤ u ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu1) (show (0 : ℝ) ≤ u + 1 by linarith)]
  have hu3ge : (1 : ℝ) ≤ u ^ 3 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu1)
      (show (0 : ℝ) ≤ u ^ 2 + u + 1 by positivity)]
  have hu3 : u ^ 3 = u * k := by rw [← hu2]; ring
  have hu4 : u ^ 4 = k ^ 2 := by rw [← hu2]; ring
  have hu9 : u ^ 9 = u * k ^ 4 := by rw [← hu2]; ring
  have hτne : τ ≠ 0 := ne_of_gt hτ
  have hu3ne : u ^ 3 ≠ 0 := ne_of_gt (by positivity)
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have hpos : (0 : ℝ) < τ * u ^ 3 := by positivity
    linarith only [hTlo, hpos]
  have hTne : (T : ℝ) ≠ 0 := ne_of_gt hTpos
  have hT2pos : (0 : ℝ) < (T : ℝ) ^ 2 := by positivity
  have hT2ne : (T : ℝ) ^ 2 ≠ 0 := ne_of_gt hT2pos
  set X : ℝ := (T : ℝ) * ((T : ℝ) + k - 1) - (2 * slackS A T + varV A T d) with hX_def
  set D : ℝ := (T : ℝ) * ((T : ℝ) + k - 1) - v * u ^ 5 + C₂ * u ^ 4 with hD_def
  have hS : (0 : ℝ) ≤ slackS A T := slackS_nonneg A T
  have hXpos : (0 : ℝ) < X := etsse_pos A T d hA0 hAd hSidon hT hd hk
  have hXD : X ≤ D := by
    rw [hX_def, hD_def]
    linarith only [hV, hS]
  have hDpos : (0 : ℝ) < D := lt_of_lt_of_le hXpos hXD
  set δ : ℝ := (k - 1) / (T : ℝ) - v * u ^ 5 / (T : ℝ) ^ 2 + C₂ * u ^ 4 / (T : ℝ) ^ 2
    with hδ_def
  have hDeq : D = (T : ℝ) ^ 2 * (1 + δ) := by
    rw [hD_def, hδ_def]
    field_simp
    ring
  have h1δ : (0 : ℝ) < 1 + δ := by
    have h : (0 : ℝ) < (T : ℝ) ^ 2 * (1 + δ) := by rw [← hDeq]; exact hDpos
    exact pos_of_mul_pos_right h (le_of_lt hT2pos)
  have h1δne : (1 + δ) ≠ 0 := ne_of_gt h1δ
  have hd_eq : (d : ℝ) = k ^ 2 * (T : ℝ) ^ 2 / X - (T : ℝ) := by
    have h := etsse A T d hA0 hAd hSidon hT hd hk
    have hXne : X ≠ 0 := ne_of_gt hXpos
    have h2 : (d : ℝ) + (T : ℝ) = k ^ 2 * (T : ℝ) ^ 2 / X := by
      rw [eq_div_iff hXne]
      exact h
    linarith only [h2]
  have hdiv : k ^ 2 * (T : ℝ) ^ 2 / D ≤ k ^ 2 * (T : ℝ) ^ 2 / X :=
    div_le_div_of_nonneg_left (by positivity) hXpos hXD
  have hfrac : k ^ 2 * (T : ℝ) ^ 2 / D = k ^ 2 / (1 + δ) := by
    rw [hDeq]
    field_simp
  have hge : k ^ 2 * (1 - δ) ≤ k ^ 2 / (1 + δ) := by
    rw [le_div_iff₀ h1δ]
    have hident : k ^ 2 * (1 - δ) * (1 + δ) = k ^ 2 - (k * δ) ^ 2 := by ring
    rw [hident]
    exact sub_le_self _ (sq_nonneg _)
  -- bound k²δ, term by term
  have hexp : k ^ 2 * δ = k ^ 2 * (k - 1) / (T : ℝ) - v * k ^ 2 * u ^ 5 / (T : ℝ) ^ 2
      + C₂ * k ^ 2 * u ^ 4 / (T : ℝ) ^ 2 := by
    rw [hδ_def]
    ring
  have ha : k ^ 2 * (k - 1) / (T : ℝ) ≤ u ^ 3 / τ := by
    have hk1' : (0 : ℝ) ≤ k - 1 := by linarith only [hk1]
    have h1 : k ^ 2 * (k - 1) / (T : ℝ) ≤ k ^ 2 * (k - 1) / (τ * u ^ 3) :=
      div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg k) hk1') (by positivity) hTlo
    have h2 : k ^ 2 * (k - 1) / (τ * u ^ 3) = (u ^ 3 - u) / τ := by
      rw [← hu4, ← hu2]
      field_simp
    have h3 : (u ^ 3 - u) / τ ≤ u ^ 3 / τ := by
      have heq : (u ^ 3 - u) / τ = u ^ 3 / τ - u / τ := by field_simp
      rw [heq]
      have hpos : (0 : ℝ) ≤ u / τ := by positivity
      linarith only [hpos]
    linarith only [h1, h2, h3]
  have hb : (v / τ ^ 2) * u ^ 3 - v * (2 * E * τ + E ^ 2) / τ ^ 4
      ≤ v * k ^ 2 * u ^ 5 / (T : ℝ) ^ 2 := by
    have hb0 : v * k ^ 2 * u ^ 5 / (T : ℝ) ^ 2 = v * u ^ 9 / (T : ℝ) ^ 2 := by
      rw [show v * k ^ 2 * u ^ 5 = v * u ^ 9 from by rw [← hu4]; ring]
    rw [hb0]
    have hT2le : (T : ℝ) ^ 2 ≤ (τ * u ^ 3 + E) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hThi)
        (show (0 : ℝ) ≤ τ * u ^ 3 + E + (T : ℝ) by positivity)]
    have hsq : (τ * u ^ 3 + E) ^ 2 ≤ τ ^ 2 * u ^ 6 + (2 * E * τ + E ^ 2) * u ^ 3 := by
      nlinarith only [hu3ge, mul_nonneg (sub_nonneg.mpr hu3ge) (sq_nonneg E)]
    have h2 : v * u ^ 9 / (τ * u ^ 3 + E) ^ 2 ≤ v * u ^ 9 / (T : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hT2pos hT2le
    have h4 : v * u ^ 9 / (τ ^ 2 * u ^ 6 + (2 * E * τ + E ^ 2) * u ^ 3)
        ≤ v * u ^ 9 / (τ * u ^ 3 + E) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    have hcan : v * u ^ 9 / (τ ^ 2 * u ^ 6 + (2 * E * τ + E ^ 2) * u ^ 3)
        = v * u ^ 6 / (τ ^ 2 * u ^ 3 + (2 * E * τ + E ^ 2)) := by
      have hfac : τ ^ 2 * u ^ 6 + (2 * E * τ + E ^ 2) * u ^ 3
          = u ^ 3 * (τ ^ 2 * u ^ 3 + (2 * E * τ + E ^ 2)) := by ring
      rw [hfac]
      field_simp
    have hden : (0 : ℝ) < τ ^ 2 * u ^ 3 + (2 * E * τ + E ^ 2) := by positivity
    have hb6 : (v / τ ^ 2) * u ^ 3 - v * (2 * E * τ + E ^ 2) / τ ^ 4
        ≤ v * u ^ 6 / (τ ^ 2 * u ^ 3 + (2 * E * τ + E ^ 2)) := by
      rw [le_div_iff₀ hden]
      have hident : ((v / τ ^ 2) * u ^ 3 - v * (2 * E * τ + E ^ 2) / τ ^ 4)
          * (τ ^ 2 * u ^ 3 + (2 * E * τ + E ^ 2))
          = v * u ^ 6 - v * (2 * E * τ + E ^ 2) ^ 2 / τ ^ 4 := by
        field_simp
        ring
      rw [hident]
      have hpos : (0 : ℝ) ≤ v * (2 * E * τ + E ^ 2) ^ 2 / τ ^ 4 := by positivity
      linarith only [hpos]
    linarith only [h2, h4, hcan, hb6]
  have hc : C₂ * k ^ 2 * u ^ 4 / (T : ℝ) ^ 2 ≤ (C₂ / τ ^ 2) * k := by
    have hc0 : C₂ * k ^ 2 * u ^ 4 / (T : ℝ) ^ 2 = C₂ * u ^ 8 / (T : ℝ) ^ 2 := by
      rw [show C₂ * k ^ 2 * u ^ 4 = C₂ * u ^ 8 from by rw [← hu4]; ring]
    rw [hc0]
    have hT2ge : τ ^ 2 * u ^ 6 ≤ (T : ℝ) ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hTlo)
        (show (0 : ℝ) ≤ τ * u ^ 3 + (T : ℝ) by positivity)]
    have hc1 : C₂ * u ^ 8 / (T : ℝ) ^ 2 ≤ C₂ * u ^ 8 / (τ ^ 2 * u ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hT2ge
    have hc2 : C₂ * u ^ 8 / (τ ^ 2 * u ^ 6) = (C₂ / τ ^ 2) * k := by
      rw [← hu2]
      field_simp
    linarith only [hc1, hc2]
  have hδbound : k ^ 2 * δ ≤ (1 / τ - v / τ ^ 2) * u ^ 3 + (C₂ / τ ^ 2) * k
      + v * (2 * E * τ + E ^ 2) / τ ^ 4 := by
    calc k ^ 2 * δ
        = k ^ 2 * (k - 1) / (T : ℝ) - v * k ^ 2 * u ^ 5 / (T : ℝ) ^ 2
          + C₂ * k ^ 2 * u ^ 4 / (T : ℝ) ^ 2 := hexp
      _ ≤ u ^ 3 / τ - (v / τ ^ 2 * u ^ 3 - v * (2 * E * τ + E ^ 2) / τ ^ 4)
          + C₂ / τ ^ 2 * k :=
        add_le_add (sub_le_sub ha hb) hc
      _ = (1 / τ - v / τ ^ 2) * u ^ 3 + (C₂ / τ ^ 2) * k
          + v * (2 * E * τ + E ^ 2) / τ ^ 4 := by ring
  -- assemble
  have hfinal : k ^ 2 - (τ + 1 / τ - v / τ ^ 2) * u ^ 3
      - (C₂ / τ ^ 2 + v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * k ≤ (d : ℝ) := by
    have hcoeff : (0 : ℝ) ≤ C₂ / τ ^ 2 + v * (2 * E * τ + E ^ 2) / τ ^ 4 + E := by positivity
    have hkey : (C₂ / τ ^ 2 + v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * 1
        ≤ (C₂ / τ ^ 2 + v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * k :=
      mul_le_mul_of_nonneg_left hk1 hcoeff
    have hkey2 : (v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * 1
        ≤ (v * (2 * E * τ + E ^ 2) / τ ^ 4 + E) * u ^ 2 :=
      mul_le_mul_of_nonneg_left hu2ge (by positivity)
    have hdlo : k ^ 2 - k ^ 2 * δ - (T : ℝ) ≤ (d : ℝ) := by
      rw [hd_eq]
      linarith only [hdiv, hfrac, hge]
    rw [hu2] at hkey2
    linarith only [hdlo, hδbound, hThi, hkey, hkey2]
  exact hfinal

end Erdos30
