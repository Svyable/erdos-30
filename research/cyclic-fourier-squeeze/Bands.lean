import Mathlib

open Finset BigOperators

namespace SidonCyclicBands

/-- Triangular rank mass; same elementary proof as SidonTwoFront.distinct_sum_min. -/
theorem rank_mass (s : Finset ℕ) :
    (s.card : ℝ) * ((s.card : ℝ)-1) ≤ 2 * ∑ i ∈ s, (i : ℝ) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => (lt_irrefl a) (ha a h)
    have hc : s.card ≤ a := by
      calc s.card ≤ (range a).card := card_le_card (fun x hx => mem_range.mpr (ha x hx))
           _ = a := card_range a
    have hc' : (s.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hc
    rw [card_insert_of_notMem hn, sum_insert hn]
    push_cast
    nlinarith [ih]

theorem shifted_rank_min (s : Finset ℕ) (a : ℕ) (ha : ∀ x ∈ s, a ≤ x) :
    (s.card : ℝ)*((s.card : ℝ)-1) + 2*(s.card : ℝ)*a
      ≤ 2*∑ i ∈ s, (i : ℝ) := by
  let f : ℕ → ℕ := fun x => x-a
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy h
    have h1 := ha x hx
    have h2 := ha y hy
    change x-a=y-a at h
    omega
  have h := rank_mass (s.image f)
  rw [card_image_of_injOn hi, sum_image hi] at h
  have he : (∑ i ∈ s, (f i : ℝ)) = (∑ i ∈ s, (i : ℝ))-(s.card : ℝ)*a := by
    calc
      (∑ i ∈ s, (f i : ℝ)) = ∑ i ∈ s, ((i : ℝ)-(a : ℝ)) := by
        apply sum_congr rfl
        intro i hm
        exact Nat.cast_sub (ha i hm)
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [he] at h
  linarith

theorem rank_max (s : Finset ℕ) (b : ℕ) (hb : ∀ x ∈ s, x ≤ b) :
    2*(∑ i ∈ s, (i : ℝ)) + (s.card : ℝ)*((s.card : ℝ)-1)
      ≤ 2*(s.card : ℝ)*b := by
  let f : ℕ → ℕ := fun x => b-x
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy h
    have h1 := hb x hx
    have h2 := hb y hy
    change b-x=b-y at h
    omega
  have h := rank_mass (s.image f)
  rw [card_image_of_injOn hi, sum_image hi] at h
  have he : (∑ i ∈ s, (f i : ℝ)) = (s.card : ℝ)*b-∑ i ∈ s, (i : ℝ) := by
    calc
      (∑ i ∈ s, (f i : ℝ)) = ∑ i ∈ s, ((b : ℝ)-(i : ℝ)) := by
        apply sum_congr rfl
        intro i hm
        exact Nat.cast_sub (hb i hm)
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [he] at h
  linarith

/-- If a rank band has few low outliers and no excess mass, high outliers
    pay quadratically. Here V is the missing slots and H the high outliers.
    The precise band application is supplied by band_tail. -/
theorem high_tail (H V : Finset ℕ) (b l : ℕ) (err : ℝ)
    (hH : ∀ x ∈ H, b < x) (hV : ∀ x ∈ V, x ≤ b)
    (hc : V.card = H.card+l)
    (hm : (∑ i ∈ H, (i : ℝ)) ≤ (∑ i ∈ V, (i : ℝ))+err) :
    (H.card : ℝ)^2 ≤ (l : ℝ)*b+err := by
  have h1 := shifted_rank_min H (b+1) (fun x hx => Nat.succ_le_of_lt (hH x hx))
  have h2 := rank_max V b hV
  have hc' : (V.card : ℝ) = (H.card : ℝ)+l := by exact_mod_cast hc
  rw [hc'] at h2
  push_cast at h1
  have hl : 0 ≤ (l : ℝ)*((l : ℝ)-1) := by
    by_cases hz : l=0
    · simp [hz]
    · have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hl1)
  have hp : 0 ≤ (l : ℝ)*(H.card : ℝ) := by positivity
  nlinarith

/-- Actual finite band comparison, no asymptotic or probabilistic input. -/
theorem band_tail (S T : Finset ℕ) (b : ℕ) (err : ℝ)
    (hT : ∀ x ∈ T, x ≤ b) (hc : S.card=T.card)
    (hm : (∑ i ∈ S, (i : ℝ)) ≤ (∑ i ∈ T, (i : ℝ))+err) :
    ((S.filter fun x => b<x).card : ℝ)^2 ≤
      (((S \ T).filter fun x => x≤b).card : ℝ)*b+err := by
  let H := S.filter (fun x => b<x)
  let V := T \ S
  let L := (S \ T).filter (fun x => x≤b)
  have hh : H ⊆ S \ T := by
    intro x hx
    have h := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨h.1, fun ht => (not_le_of_gt h.2) (hT x ht)⟩
  have hu : H ∪ L = S \ T := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h | h
      · exact hh h
      · exact (mem_filter.mp h).1
    · intro hx
      by_cases h : b<x
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hx,le_of_not_gt h⟩)
  have hd : Disjoint H L := by
    rw [disjoint_left]
    intro x h1 h2
    exact (not_le_of_gt (mem_filter.mp h1).2) (mem_filter.mp h2).2
  have hS : (S \ T) ∪ (S ∩ T) = S := by ext x; simp; tauto
  have hT' : V ∪ (S ∩ T) = T := by ext x; simp [V]; tauto
  have hsD : Disjoint (S \ T) (S ∩ T) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).2
  have htD : Disjoint V (S ∩ T) := by
    rw [disjoint_left]
    intro x h1 h2
    exact (mem_sdiff.mp h1).2 (mem_inter.mp h2).1
  have hcardS := card_union_of_disjoint hsD
  have hcardT := card_union_of_disjoint htD
  rw [hS] at hcardS
  rw [hT'] at hcardT
  have hcardHL := card_union_of_disjoint hd
  rw [hu] at hcardHL
  have hcount : V.card=H.card+L.card := by omega
  have hsSum := sum_union (f := fun i : ℕ => (i : ℝ)) hsD
  have htSum := sum_union (f := fun i : ℕ => (i : ℝ)) htD
  have hHL := sum_union (f := fun i : ℕ => (i : ℝ)) hd
  rw [hS] at hsSum
  rw [hT'] at htSum
  rw [hu] at hHL
  have hL : 0 ≤ ∑ i ∈ L, (i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hmass : (∑ i ∈ H, (i : ℝ)) ≤ (∑ i ∈ V, (i : ℝ))+err := by linarith
  exact high_tail H V b L.card err (fun x hx => (mem_filter.mp hx).2)
    (fun x hx => hT x (mem_sdiff.mp hx).1) hcount hmass

/-- Finite Fourier positivity, applicable to every block of consecutive
    centered cyclic gap sums. -/
theorem cosine_gram_nonneg {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, Real.cos (x j-x i) := by
  simp_rw [Real.cos_sub, sum_add_distrib, ← sum_mul]
  rw [← mul_sum, ← mul_sum]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

end SidonCyclicBands
#print axioms SidonCyclicBands.band_tail
#print axioms SidonCyclicBands.high_tail
#print axioms SidonCyclicBands.cosine_gram_nonneg
