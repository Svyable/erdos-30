/-
Erdős #30 — C-ALIGN scale-selection falsifier (internal, no coefficient claimed).

The scale-selection lemma left open in `research/ALIGN-DEFICIT.md` §5
(PR #24) asserts a uniform `c > 0` such that every Sidon atom cluster
`L₀` of size `m` (no width hypothesis) has a subcluster scale `q` and
threshold `t` with shell deficit `≥ c·m²`.  This file kills that
statement as stated: the digit-separated geometric family

  `point m i = i + B·i² + B²·3^i`,   `B = 4m² + 1`,   `i < m`,

is Sidon (pair sums are injective: base-`B` digits recover `i + j` and
`i² + j²`, hence `{i, j}`), yet for every subcluster `A'`, threshold
`t`, and shell cap `S` covering `A'`,

  `#{a + b > t} ≤ 2·#{shell differences in (t, S]} + 9m`,

so the deficit coefficient is `O(1/m)`, not `≥ c > 0`.  The missing
hypothesis is a width bound: this family has width `≈ B²·3^m`, i.e.
`width / m²` is unbounded.  Any revived scale-selection lemma must
carry a width parameter `W = D/m²` with `c = c(W) → 0` as `W → ∞`
(at most `O(1/log W)` along this family), or use coexistence of the
atom cluster with the bulk/cont profile, not the atom alone.

No uniform ε, no δ, no coefficient for #30 is claimed; ML/OWN = JCO
remains the single open gate.  See `ALIGN-FALSIFIER.md`.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic

open Finset

namespace AlignFalsifier

/-- Digit base, larger than any digit sum `i + j` or `i² + j²`, `i, j < m`. -/
def B (m : ℕ) : ℕ := 4 * m ^ 2 + 1

/-- Geometric location of the `i`-th point. -/
def loc (m i : ℕ) : ℕ := (B m) ^ 2 * 3 ^ i

/-- The falsifier points: digit-separated, geometric locations. -/
def point (m i : ℕ) : ℕ := i + B m * i ^ 2 + loc m i

theorem B_pos (m : ℕ) : 0 < B m := by unfold B; positivity

theorem loc_pos (m i : ℕ) : 0 < loc m i := by
  unfold loc
  exact Nat.mul_pos (pow_pos (B_pos m) 2) (pow_pos (by norm_num) i)

/-- Point bounds: `loc ≤ point ≤ (3/2)·loc` for `i < m`. -/
theorem point_bounds {m i : ℕ} (hm : 1 ≤ m) (hi : i < m) :
    loc m i ≤ point m i ∧ 2 * point m i ≤ 3 * loc m i := by
  constructor
  · unfold point
    omega
  · have hi2 : i ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hi.le 2
    have hloc : (B m) ^ 2 ≤ loc m i := by
      unfold loc
      have h3 : 1 ≤ 3 ^ i := Nat.one_le_pow i 3 (by norm_num)
      nlinarith [sq_nonneg (B m)]
    unfold point B at *
    nlinarith [hi2, hloc, hm, hi, sq_nonneg (m : ℕ), Nat.zero_le i]

/-- **Sidon property**: pair sums of the falsifier family are injective.
Base-`B` digit separation recovers `i + j` (first digit) and
`i² + j²` (second digit), hence the unordered pair `{i, j}`. -/
theorem pair_sum_inj {m i j k l : ℕ} (hm : 1 ≤ m)
    (hi : i < m) (hj : j < m) (hk : k < m) (hl : l < m)
    (h : point m i + point m j = point m k + point m l) :
    (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  set b := B m with hb
  have hbpos : 0 < b := B_pos m
  have hb1 : i + j < b ∧ k + l < b := by
    unfold B at hb
    constructor <;> nlinarith [hm, hi, hj, hk, hl, sq_nonneg (m : ℕ)]
  have hb2 : i ^ 2 + j ^ 2 < b ∧ k ^ 2 + l ^ 2 < b := by
    unfold B at hb
    have h1 : i ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hi (by norm_num)
    have h2 : j ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hj (by norm_num)
    have h3 : k ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hk (by norm_num)
    have h4 : l ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hl (by norm_num)
    constructor <;> omega
  have e1 : point m i + point m j
      = (i + j) + b * ((i ^ 2 + j ^ 2) + b * (3 ^ i + 3 ^ j)) := by
    unfold point loc
    ring
  have e2 : point m k + point m l
      = (k + l) + b * ((k ^ 2 + l ^ 2) + b * (3 ^ k + 3 ^ l)) := by
    unfold point loc
    ring
  rw [e1, e2] at h
  have hsum1 : i + j = k + l := by
    have hmod := congrArg (· % b) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb1.1, Nat.mod_eq_of_lt hb1.2] at hmod
    exact hmod
  have hT : (i ^ 2 + j ^ 2) + b * (3 ^ i + 3 ^ j)
      = (k ^ 2 + l ^ 2) + b * (3 ^ k + 3 ^ l) := by
    have hmul : b * ((i ^ 2 + j ^ 2) + b * (3 ^ i + 3 ^ j))
        = b * ((k ^ 2 + l ^ 2) + b * (3 ^ k + 3 ^ l)) := by omega
    exact Nat.mul_left_cancel hbpos hmul
  have hsum2 : i ^ 2 + j ^ 2 = k ^ 2 + l ^ 2 := by
    have hmod := congrArg (· % b) hT
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hb2.1, Nat.mod_eq_of_lt hb2.2] at hmod
    exact hmod
  have h1 : (i : ℤ) + j = k + l := by exact_mod_cast hsum1
  have h2 : (i : ℤ) ^ 2 + j ^ 2 = k ^ 2 + l ^ 2 := by exact_mod_cast hsum2
  have hsq : ((i : ℤ) - j) ^ 2 = ((k : ℤ) - l) ^ 2 := by
    have e3 : ((i : ℤ) - j) ^ 2 = 2 * ((i : ℤ) ^ 2 + j ^ 2) - ((i : ℤ) + j) ^ 2 := by ring
    have e4 : ((k : ℤ) - l) ^ 2 = 2 * ((k : ℤ) ^ 2 + l ^ 2) - ((k : ℤ) + l) ^ 2 := by ring
    rw [e3, e4, h1, h2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hcase | hcase
  · left
    constructor <;> omega
  · right
    constructor <;> omega

/-- Tail pairs of a subcluster at threshold `t`. -/
def tailPairs (m t : ℕ) (A' : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A' ×ˢ A').filter (fun p => t < point m p.1 + point m p.2)

/-- Ordered difference pairs of a subcluster above threshold `t`. -/
def diffPairs (m t : ℕ) (A' : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A' ×ˢ A').filter (fun p => t < point m p.1 - point m p.2)

/-- Distinct shell differences in `(t, S]` of the whole family. -/
def shellDiffs (m t S : ℕ) : Finset ℕ :=
  ((Finset.range m ×ˢ Finset.range m).filter
    (fun p => t < point m p.1 - point m p.2
      ∧ point m p.1 - point m p.2 ≤ S)).image
    (fun p => point m p.1 - point m p.2)

/-- At most four geometric locations lie in `(t/2, 2t]`: locations
grow by a factor `3`, the interval has ratio `4`. -/
theorem card_loc_window_le {m t : ℕ} :
    ((Finset.range m).filter (fun j => t < 2 * loc m j ∧ loc m j ≤ 2 * t)).card
      ≤ 4 := by
  classical
  set J := (Finset.range m).filter (fun j => t < 2 * loc m j ∧ loc m j ≤ 2 * t) with hJ
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have : J = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      rw [hJ, Finset.mem_filter] at hj
      have := loc_pos m j
      omega
    rw [this]
    simp
  · have hmaps : ∀ j ∈ J, (2 * loc m j) / t ∈ Finset.Icc 1 4 := by
      intro j hj
      rw [hJ, Finset.mem_filter] at hj
      rw [Finset.mem_Icc]
      constructor
      · rw [Nat.le_div_iff_mul_le ht]
        omega
      · rw [Nat.div_le_iff_le_mul ht]
        omega
    have hkey : ∀ a ∈ J, ∀ b ∈ J, a < b → (2 * loc m a) / t ≠ (2 * loc m b) / t := by
      intro a ha b hb hab heq
      rw [hJ, Finset.mem_filter] at ha hb
      set v := (2 * loc m a) / t with hv
      have hv1 : 1 ≤ v := by
        rw [hv, Nat.le_div_iff_mul_le ht]
        omega
      have hle : v * t ≤ 2 * loc m a := Nat.div_mul_le_self _ _
      have hlt : 2 * loc m b < (v + 1) * t := by
        have hdiv : 2 * loc m b / t < v + 1 := by rw [← heq]; omega
        exact (Nat.div_lt_iff_lt_mul ht).mp hdiv
      have hloc : 3 * loc m a ≤ loc m b := by
        unfold loc
        have h3 : 3 ^ (a + 1) ≤ 3 ^ b :=
          Nat.pow_le_pow_right (by norm_num) hab
        have h3' : 3 ^ (a + 1) = 3 * 3 ^ a := by ring
        nlinarith [h3, h3', sq_nonneg (B m)]
      have heq2 : (v + 1) * t = v * t + t := by ring
      have hvt : t ≤ v * t := by nlinarith [hv1, ht]
      omega
    have hinj : Set.InjOn (fun j => (2 * loc m j) / t) J := by
      intro a ha b hb hab
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (hkey a ha b hb h)
      · exact h
      · exact absurd hab.symm (hkey b hb a ha h)
    calc J.card ≤ (Finset.Icc 1 4).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
      _ = 4 := by decide

/-- **Pair-deficit bound for the falsifier family.**  For every
subcluster `A'` and threshold `t`, tail pairs exceed twice the
ordered difference pairs by at most `9m`: off-diagonal tail pairs
whose larger index is outside the location window `(t/2, 2t]` are
already difference pairs; the window contains at most four indices,
contributing at most `8m` pairs, and the diagonal at most `m`. -/
theorem tail_le_two_mul_diff_add {m t : ℕ} (hm : 1 ≤ m)
    {A' : Finset ℕ} (hA' : ∀ i ∈ A', i < m) :
    (tailPairs m t A').card ≤ 2 * (diffPairs m t A').card + 9 * m := by
  classical
  set T := tailPairs m t A' with hT
  set D := diffPairs m t A' with hD
  set J := (Finset.range m).filter (fun j => t < 2 * loc m j ∧ loc m j ≤ 2 * t) with hJ
  set E1 := T.filter (fun p => p.1 = p.2) with hE1
  set E2 := T.filter (fun p => max p.1 p.2 ∈ J) with hE2
  set R := T.filter (fun p => p.1 ≠ p.2 ∧ max p.1 p.2 ∉ J) with hR
  have hA'card : A'.card ≤ m := by
    have hsub : A' ⊆ Finset.range m := by
      intro i hi
      exact Finset.mem_range.mpr (hA' i hi)
    calc A'.card ≤ (Finset.range m).card := Finset.card_le_card hsub
      _ = m := Finset.card_range m
  have hTle : T.card ≤ E1.card + E2.card + R.card := by
    have hsub : T ⊆ E1 ∪ E2 ∪ R := by
      intro p hp
      by_cases hdiag : p.1 = p.2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hp, hdiag⟩))
      · by_cases hwin : max p.1 p.2 ∈ J
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, hwin⟩))
        · exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hp, hdiag, hwin⟩)
    calc T.card ≤ (E1 ∪ E2 ∪ R).card := Finset.card_le_card hsub
      _ ≤ (E1 ∪ E2).card + R.card := Finset.card_union_le _ _
      _ ≤ E1.card + E2.card + R.card := by
          have := Finset.card_union_le E1 E2
          omega
  have hE1le : E1.card ≤ m := by
    have hsub : E1 ⊆ (Finset.range m).image (fun i => (i, i)) := by
      intro p hp
      simp only [hE1, hT, tailPairs, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨ha, -⟩, -⟩, hdiag⟩ := hp
      apply Finset.mem_image.mpr
      refine ⟨p.1, Finset.mem_range.mpr (hA' p.1 ha), ?_⟩
      exact Prod.ext rfl hdiag
    calc E1.card ≤ ((Finset.range m).image (fun i => (i, i))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.range m).card := Finset.card_image_le
      _ = m := Finset.card_range m
  have hE2le : E2.card ≤ 8 * m := by
    have hsub : E2 ⊆ J.biUnion (fun j => ({j} ×ˢ A') ∪ (A' ×ˢ {j})) := by
      intro p hp
      simp only [hE2, hT, tailPairs, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨⟨ha, hb⟩, -⟩, hwin⟩ := hp
      apply Finset.mem_biUnion.mpr
      refine ⟨max p.1 p.2, hwin, ?_⟩
      rcases le_total p.1 p.2 with hle | hle
      · have hmax : max p.1 p.2 = p.2 := max_eq_right hle
        apply Finset.mem_union_right
        rw [Finset.mem_product]
        exact ⟨ha, by rw [hmax]; exact Finset.mem_singleton_self p.2⟩
      · have hmax : max p.1 p.2 = p.1 := max_eq_left hle
        apply Finset.mem_union_left
        rw [Finset.mem_product]
        exact ⟨by rw [hmax]; exact Finset.mem_singleton_self p.1, hb⟩
    calc E2.card ≤ (J.biUnion (fun j => ({j} ×ˢ A') ∪ (A' ×ˢ {j}))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ j ∈ J, (({j} ×ˢ A') ∪ (A' ×ˢ {j})).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, (2 * m) := by
          apply Finset.sum_le_sum
          intro j _
          calc (({j} ×ˢ A') ∪ (A' ×ˢ {j})).card
              ≤ ({j} ×ˢ A').card + (A' ×ˢ {j}).card := Finset.card_union_le _ _
            _ = A'.card + A'.card := by
                simp
            _ ≤ 2 * m := by omega
      _ = J.card * (2 * m) := by simp [Finset.sum_const]
      _ ≤ 8 * m := by
          have hJcard : J.card ≤ 4 := card_loc_window_le
          nlinarith [hJcard, hm]
  have hRle : R.card ≤ 2 * D.card := by
    set f : ℕ × ℕ → (ℕ × ℕ) × Bool :=
      fun p => if p.2 < p.1 then ((p.1, p.2), true) else ((p.2, p.1), false) with hf
    have hmaps : ∀ p ∈ R, f p ∈ D ×ˢ (Finset.univ : Finset Bool) := by
      intro p hp
      rw [hR, Finset.mem_filter] at hp
      obtain ⟨hpT, hne, hwin⟩ := hp
      rw [hT, tailPairs, Finset.mem_filter, Finset.mem_product] at hpT
      obtain ⟨⟨ha, hb⟩, htail⟩ := hpT
      have ha' := hA' p.1 ha
      have hb' := hA' p.2 hb
      -- The larger index `u` has `loc u > 2t`, else it is in the window.
      have hdiff : t < point m (max p.1 p.2) - point m (min p.1 p.2) := by
        set u := max p.1 p.2 with hu
        set v := min p.1 p.2 with hv
        have huv : v < u := by
          rcases lt_trichotomy p.1 p.2 with h | h | h
          · rw [hu, hv, max_eq_right h.le, min_eq_left h.le]; exact h
          · exact absurd h hne
          · rw [hu, hv, max_eq_left h.le, min_eq_right h.le]; exact h
        have hu' : u < m := by
          rcases le_total p.1 p.2 with hle | hle
          · rw [hu, max_eq_right hle]; exact hb'
          · rw [hu, max_eq_left hle]; exact ha'
        have hv' : v < m := lt_trans huv hu'
        have hbu := point_bounds hm hu'
        have hbv := point_bounds hm hv'
        have hloc : 3 * loc m v ≤ loc m u := by
          unfold loc
          have h3 : 3 ^ (v + 1) ≤ 3 ^ u :=
            Nat.pow_le_pow_right (by norm_num) huv
          have h3' : 3 ^ (v + 1) = 3 * 3 ^ v := by ring
          nlinarith [h3, h3', sq_nonneg (B m)]
        have hsumloc : t < 2 * loc m u := by
          have hsmall : 2 * point m v ≤ loc m u := by omega
          have hlarge : 2 * point m u ≤ 3 * loc m u := hbu.2
          rcases le_total p.1 p.2 with hle | hle
          · have ev : v = p.1 := by rw [hv, min_eq_left hle]
            have eu : u = p.2 := by rw [hu, max_eq_right hle]
            have hsmall' : 2 * point m p.1 ≤ loc m u := by
              rw [← ev]; exact hsmall
            have hlarge' : 2 * point m p.2 ≤ 3 * loc m u := by
              rw [← eu]; exact hlarge
            omega
          · have ev : v = p.2 := by rw [hv, min_eq_right hle]
            have eu : u = p.1 := by rw [hu, max_eq_left hle]
            have hsmall' : 2 * point m p.2 ≤ loc m u := by
              rw [← ev]; exact hsmall
            have hlarge' : 2 * point m p.1 ≤ 3 * loc m u := by
              rw [← eu]; exact hlarge
            omega
        have hloc2t : 2 * t < loc m u := by
          by_contra hle
          push Not at hle
          exact hwin (by
            rw [hJ, Finset.mem_filter]
            exact ⟨Finset.mem_range.mpr hu', hsumloc, by omega⟩)
        omega
      by_cases hcase : p.2 < p.1
      · have hmax : max p.1 p.2 = p.1 := max_eq_left hcase.le
        have hmin : min p.1 p.2 = p.2 := min_eq_right hcase.le
        rw [hmax, hmin] at hdiff
        rw [hf]
        simp only [hcase, ite_true, Finset.mem_product]
        refine ⟨?_, Finset.mem_univ true⟩
        rw [hD, diffPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hb⟩, hdiff⟩
      · have hlt : p.1 < p.2 := by omega
        have hmax : max p.1 p.2 = p.2 := max_eq_right hlt.le
        have hmin : min p.1 p.2 = p.1 := min_eq_left hlt.le
        rw [hmax, hmin] at hdiff
        rw [hf]
        simp only [hcase, ite_false, Finset.mem_product]
        refine ⟨?_, Finset.mem_univ false⟩
        rw [hD, diffPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hb, ha⟩, hdiff⟩
    have hinj : Set.InjOn f R := by
      intro p _ q _ hpq
      rw [hf] at hpq
      simp only [] at hpq
      by_cases hp1 : p.2 < p.1 <;> by_cases hq1 : q.2 < q.1 <;>
        simp [hp1, hq1] at hpq
      · exact hpq
      · exact Prod.ext hpq.2 hpq.1
    calc R.card ≤ (D ×ˢ (Finset.univ : Finset Bool)).card :=
          Finset.card_le_card_of_injOn f hmaps hinj
      _ = 2 * D.card := by
          rw [Finset.card_product]
          simp
          ring
  omega

/-- **Shell-deficit bound**: tail pairs exceed twice the distinct
shell differences in `(t, S]` by at most `9m`, for any cap `S`
covering the subcluster.  Difference pairs inject into shell
differences by the Sidon property. -/
theorem tail_le_two_mul_shell_add {m t S : ℕ} (hm : 1 ≤ m)
    {A' : Finset ℕ} (hA' : ∀ i ∈ A', i < m)
    (hS : ∀ a ∈ A', point m a ≤ S) :
    (tailPairs m t A').card ≤ 2 * (shellDiffs m t S).card + 9 * m := by
  classical
  have hDle : (diffPairs m t A').card ≤ (shellDiffs m t S).card := by
    apply Finset.card_le_card_of_injOn (fun p => point m p.1 - point m p.2)
    · intro p hp
      simp only [Finset.mem_coe, diffPairs, Finset.mem_filter,
        Finset.mem_product] at hp
      obtain ⟨⟨ha, hb⟩, hdiff⟩ := hp
      rw [Finset.mem_coe, shellDiffs]
      apply Finset.mem_image.mpr
      refine ⟨p, ?_, rfl⟩
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_range.mpr (hA' p.1 ha),
        Finset.mem_range.mpr (hA' p.2 hb)⟩, hdiff, ?_⟩
      have h1 := hS p.1 ha
      omega
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, diffPairs, Finset.mem_filter,
        Finset.mem_product] at hp hq
      obtain ⟨⟨ha, hb⟩, hdiffp⟩ := hp
      obtain ⟨⟨hc, hd⟩, hdiffq⟩ := hq
      simp only [] at hpq
      have hsum : point m p.1 + point m q.2 = point m q.1 + point m p.2 := by
        omega
      rcases pair_sum_inj hm (hA' p.1 ha) (hA' q.2 hd) (hA' q.1 hc)
          (hA' p.2 hb) hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2.symm
      · -- `p.1 = p.2` contradicts `t < point p.1 - point p.2`.
        rw [h1] at hdiffp
        simp at hdiffp
  have h := tail_le_two_mul_diff_add (t := t) hm hA'
  omega

/-- **Scale-selection as stated is false**: there is no uniform
`c > 0` forcing shell deficit `≥ c·m²` at some subcluster scale for
every Sidon cluster of size `m` without a width hypothesis.  The
falsifier family has deficit at most `9m` at every scale/threshold. -/
theorem not_exists_uniform_deficit :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 1 ≤ m → ∃ A' : Finset ℕ, ∃ t S : ℕ,
        (∀ i ∈ A', i < m) ∧ (∀ a ∈ A', point m a ≤ S)
          ∧ c * (m : ℝ) ^ 2
            ≤ (tailPairs m t A').card - 2 * (shellDiffs m t S).card := by
  rintro ⟨c, hc, hforce⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max (9 / c) 1)
  have hm1 : 1 ≤ m := by
    have h1 : (1 : ℝ) < m := lt_of_le_of_lt (le_max_right _ _) hm
    exact_mod_cast h1.le
  obtain ⟨A', t, S, hA', hS, hdef⟩ := hforce m hm1
  have hbound := tail_le_two_mul_shell_add (t := t) hm1 hA' hS
  have hbound' : ((tailPairs m t A').card : ℝ)
      - 2 * (shellDiffs m t S).card ≤ 9 * m := by
    have h : ((tailPairs m t A').card : ℝ)
        ≤ 2 * (shellDiffs m t S).card + 9 * m := by exact_mod_cast hbound
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hcm : 9 < c * m := by
    have h1 : 9 / c < m := lt_of_le_of_lt (le_max_left _ _) hm
    rw [div_lt_iff₀ hc] at h1
    linarith
  nlinarith [hdef, hbound', hcm, hmpos]

#print axioms pair_sum_inj
#print axioms card_loc_window_le
#print axioms tail_le_two_mul_diff_add
#print axioms tail_le_two_mul_shell_add
#print axioms not_exists_uniform_deficit

end AlignFalsifier
