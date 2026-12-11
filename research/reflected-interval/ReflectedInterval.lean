import Mathlib

/-! A finite discrepancy bound for reflected triples. No limiting profile is assumed. -/

open scoped BigOperators

namespace SidonReflectedInterval

def prefixCount (M : Finset ℤ) (j : ℤ) : ℤ :=
  ((M.filter (fun z => z ≤ j)).card : ℤ)

def clip (N j : ℤ) : ℤ := max 0 (min N j)

/-- Clipping a translated interval cannot increase its length, and loses at most
the magnitude of the translation when the original interval is inside the box. -/
theorem clip_length {N u v e : ℤ} (hu : 0 ≤ u) (hv : v ≤ N) (huv : u ≤ v) :
    0 ≤ (v - u) - (clip N (v + e) - clip N (u + e)) ∧
    (v - u) - (clip N (v + e) - clip N (u + e)) ≤ |e| := by
  unfold clip
  rcases le_total 0 e with h | h
  · rw [abs_of_nonneg h]
    omega
  · rw [abs_of_nonpos h]
    omega

private theorem clipped_iff {N j z : ℤ} (hz0 : 1 ≤ z) (hzN : z ≤ N) :
    z ≤ clip N j ↔ z ≤ j := by
  unfold clip
  omega

/-- The number of marks in a clipped translated interval is a prefixCount difference. -/
theorem card_translated (M : Finset ℤ) {N u v e : ℤ}
    (hM : ∀ z ∈ M, 1 ≤ z ∧ z ≤ N) (huv : u ≤ v) :
    ((M.filter (fun z => u + e < z ∧ z ≤ v + e)).card : ℤ) =
      prefixCount M (clip N (v + e)) - prefixCount M (clip N (u + e)) := by
  classical
  have heq :
      M.filter (fun z => u + e < z ∧ z ≤ v + e) =
        (M.filter (fun z => z ≤ clip N (v + e))).filter
          (fun z => ¬ z ≤ clip N (u + e)) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlo, hhi⟩
      have hz' := hM z hz
      exact ⟨⟨hz, (clipped_iff hz'.1 hz'.2).mpr hhi⟩,
        fun h => (not_le_of_gt hlo) ((clipped_iff hz'.1 hz'.2).mp h)⟩
    · rintro ⟨⟨hz, hhi⟩, hlo⟩
      have hz' := hM z hz
      exact ⟨hz, lt_of_not_ge (fun h => hlo ((clipped_iff hz'.1 hz'.2).mpr h)),
        (clipped_iff hz'.1 hz'.2).mp hhi⟩
  have heq' : (M.filter (fun z => z ≤ clip N (v + e))).filter
        (fun z => z ≤ clip N (u + e)) = M.filter (fun z => z ≤ clip N (u + e)) := by
    ext z
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hz, _⟩, h⟩
      exact ⟨hz, h⟩
    · rintro ⟨hz, h⟩
      have hz' := hM z hz
      have h' := (clipped_iff hz'.1 hz'.2).mp h
      exact ⟨⟨hz, (clipped_iff hz'.1 hz'.2).mpr (by omega)⟩, h⟩
  have hc := Finset.card_filter_add_card_filter_not
    (s := M.filter (fun z => z ≤ clip N (v + e))) (fun z => z ≤ clip N (u + e))
  rw [heq', ← heq] at hc
  unfold prefixCount
  omega

/-- Discrepancy bound for a single translated reflection interval. -/
theorem translated_discrepancy (M : Finset ℤ) {N u v e D : ℤ}
    (hM : ∀ z ∈ M, 1 ≤ z ∧ z ≤ N)
    (hu : 0 ≤ u) (hv : v ≤ N) (huv : u ≤ v)
    (hD : ∀ j, 0 ≤ j → j ≤ N → |N * prefixCount M j - (M.card : ℤ) * j| ≤ D) :
    |N * ((M.filter (fun z => u + e < z ∧ z ≤ v + e)).card : ℤ) -
        (M.card : ℤ) * (v - u)| ≤ 2 * D + (M.card : ℤ) * |e| := by
  rw [card_translated M hM huv]
  have hN : 0 ≤ N := by omega
  have hc : ∀ j : ℤ, 0 ≤ clip N j ∧ clip N j ≤ N := by
    intro j
    unfold clip
    omega
  have hl := abs_le.mp (hD (clip N (u+e)) (hc _).1 (hc _).2)
  have hr := abs_le.mp (hD (clip N (v+e)) (hc _).1 (hc _).2)
  have hlen := clip_length (e := e) hu hv huv
  have hm : 0 ≤ (M.card : ℤ) := by positivity
  have hm₁ := mul_nonneg hm hlen.1
  have hm₂ := mul_le_mul_of_nonneg_left hlen.2 hm
  apply abs_le.mpr
  constructor <;> linarith only [hl.1, hl.2, hr.1, hr.2, hm₁, hm₂]

def reflectedCount (L M R : Finset ℤ) (a b : ℤ) : ℤ :=
  ∑ p ∈ L ×ˢ R, ((M.filter (fun z => a ≤ p.1 + p.2 - z ∧ p.1 + p.2 - z ≤ b)).card : ℤ)

private theorem abs_sum_le_budget {α : Type*} (S : Finset α) (f : α → ℤ) (B : ℤ)
    (h : ∀ x ∈ S, |f x| ≤ B) : |∑ x ∈ S, f x| ≤ (S.card : ℤ) * B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_mul]
    exact (abs_add_le _ _).trans (by
      have ha' := h a (Finset.mem_insert_self a S)
      have ht := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
      linarith)

/-- Aggregate reflection-count error. The displacement hypothesis bounds both endpoint strips. -/
theorem reflected_interval_discrepancy (L M R : Finset ℤ) {N a b D S : ℤ}
    (ha : 1 ≤ a) (hb : b ≤ N) (hab : a ≤ b)
    (hM : ∀ z ∈ M, 1 ≤ z ∧ z ≤ N)
    (hD : ∀ j, 0 ≤ j → j ≤ N → |N * prefixCount M j - (M.card : ℤ) * j| ≤ D)
    (hS : ∀ l ∈ L, ∀ r ∈ R, |l + r - (N + 1)| ≤ S) :
    |N * reflectedCount L M R a b -
        ((L.card : ℤ) * (R.card : ℤ)) * ((M.card : ℤ) * (b - a + 1))| ≤
      ((L.card : ℤ) * (R.card : ℤ)) * (2 * D + (M.card : ℤ) * S) := by
  let f : ℤ × ℤ → ℤ := fun p =>
    N * ((M.filter (fun z => a ≤ p.1 + p.2 - z ∧ p.1 + p.2 - z ≤ b)).card : ℤ) -
      (M.card : ℤ) * (b - a + 1)
  have h : ∀ p ∈ L ×ˢ R, |f p| ≤ 2 * D + (M.card : ℤ) * S := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have he : M.filter (fun z => a ≤ p.1 + p.2 - z ∧ p.1 + p.2 - z ≤ b) =
        M.filter (fun z => N - b + (p.1 + p.2 - (N + 1)) < z ∧
          z ≤ N + 1 - a + (p.1 + p.2 - (N + 1))) := by
      ext z
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hz, hlo, hhi⟩
        exact ⟨hz, by omega, by omega⟩
      · rintro ⟨hz, hlo, hhi⟩
        exact ⟨hz, by omega, by omega⟩
    dsimp only [f]
    rw [he]
    have hh := translated_discrepancy M (u := N - b) (v := N + 1 - a)
      (e := p.1 + p.2 - (N + 1)) hM (by omega) (by omega) (by omega) hD
    rw [show N + 1 - a - (N - b) = b - a + 1 by omega] at hh
    have hm : 0 ≤ (M.card : ℤ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hS p.1 hp'.1 p.2 hp'.2) hm
    exact hh.trans (by linarith only [hmul])
  have hh := abs_sum_le_budget (L ×ˢ R) f _ h
  simpa only [f, reflectedCount, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Finset.card_product, Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using hh

#print axioms clip_length
#print axioms card_translated
#print axioms translated_discrepancy
#print axioms reflected_interval_discrepancy

end SidonReflectedInterval
