import Mathlib

open Finset

namespace SidonTwoFront

/-- Nonnegative distinct integer ranks have at least triangular mass. -/
theorem distinct_sum_min (s : Finset ℕ) :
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

/-- Distinct cyclic gap lengths improve the trivial largest-gap bound.
    The caller supplies the actual gap finset (so cyclic uniqueness and
    telescoping the period are explicit prerequisites). -/
theorem distinct_gap_upper (s : Finset ℕ) (G : ℕ) (hb : ∀ x ∈ s, x ≤ G) :
    2 * (∑ i ∈ s, (i : ℝ)) + (s.card : ℝ)*((s.card : ℝ)-1)
      ≤ 2*(s.card : ℝ)*(G : ℝ) := by
  let f : ℕ → ℕ := fun x => G-x
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro x hx y hy h
    have hx' := hb x hx
    have hy' := hb y hy
    change G-x=G-y at h
    omega
  have hc : (s.image f).card = s.card := card_image_of_injOn hi
  have h := distinct_sum_min (s.image f)
  rw [hc, sum_image hi] at h
  have he : (∑ i ∈ s, (f i : ℝ)) = (s.card : ℝ)*(G : ℝ) - ∑ i ∈ s, (i : ℝ) := by
    calc
      (∑ i ∈ s, (f i : ℝ)) = ∑ i ∈ s, ((G : ℝ)-(i : ℝ)) := by
        apply sum_congr rfl
        intro i hi'
        exact Nat.cast_sub (hb i hi')
      _ = _ := by rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [he] at h
  linarith

/-- A represented residue shorter than the excised circular gap is
    necessarily an actual positive integer difference. -/
theorem short_cover {N m d a b z : ℤ}
    (ha : 0 ≤ a ∧ a < N) (hb : 0 ≤ b ∧ b < N)
    (hd : 0 < d) (hgap : d ≤ m-N) (he : b-a = d+z*m) :
    b-a=d := by
  have hm : 0 ≤ m := by omega
  by_cases hz : z=0
  · simp [hz] at he
    exact he
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have hle : z*m ≤ -m := by
        calc z*m ≤ (-1 : ℤ)*m := mul_le_mul_of_nonneg_right (by omega) hm
             _ = -m := by ring
      omega
    · have hge : m ≤ z*m := by
        calc m = (1 : ℤ)*m := by ring
             _ ≤ z*m := mul_le_mul_of_nonneg_right (by omega) hm
      omega

def covered (A : Finset ℤ) (d : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, b-a=d

def modCovered (A : Finset ℤ) (m d : ℤ) : Prop :=
  ∃ a ∈ A, ∃ b ∈ A, ∃ z : ℤ, b-a=d+z*m

/-- Missing short integer lags are exactly missing modular lags. -/
theorem short_cover_iff (A : Finset ℤ) {N m d : ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a < N)
    (hd : 0 < d) (hgap : d ≤ m-N) :
    covered A d ↔ modCovered A m d := by
  constructor
  · rintro ⟨a,ha,b,hb,h⟩
    exact ⟨a,ha,b,hb,0,by simpa using h⟩
  · rintro ⟨a,ha,b,hb,z,h⟩
    exact ⟨a,ha,b,hb,short_cover (hA a ha) (hA b hb) hd hgap h⟩

noncomputable def window (A : Finset ℤ) (r x : ℝ) : Finset ℤ :=
  A.filter (fun a => x-r < (a : ℝ) ∧ (a : ℝ) ≤ x)

/-- Wider windows split into disjoint shorter windows on the same A. -/
theorem window_add (A : Finset ℤ) (r s x : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (window A (r+s) x).card =
      (window A r x).card + (window A s (x-r)).card := by
  classical
  have hu : window A (r+s) x = window A r x ∪ window A s (x-r) := by
    ext a
    simp only [window, mem_filter, mem_union]
    constructor
    · rintro ⟨ha,hlo,hhi⟩
      by_cases h : x-r < (a : ℝ)
      · exact Or.inl ⟨ha,h,hhi⟩
      · exact Or.inr ⟨ha,by linarith,by linarith⟩
    · rintro (⟨ha,hlo,hhi⟩ | ⟨ha,hlo,hhi⟩)
      · exact ⟨ha,by linarith,hhi⟩
      · exact ⟨ha,by linarith,by linarith⟩
  have hd : Disjoint (window A r x) (window A s (x-r)) := by
    rw [disjoint_left]
    intro a ha hb
    have h₁ := (mem_filter.mp ha).2.1
    have h₂ := (mem_filter.mp hb).2.2
    linarith
  rw [hu,card_union_of_disjoint hd]

/-- The renewal target is also a primitive difference, hence width
    addition is exact for it without any limiting interchange. -/
def profile (P : ℝ → ℝ) (r x : ℝ) : ℝ := P x-P (x-r)

theorem profile_add (P : ℝ → ℝ) (r s x : ℝ) :
    profile P (r+s) x = profile P r x + profile P s (x-r) := by
  unfold profile
  rw [show x-(r+s)=x-r-s by ring]
  ring

/-- Uniform analytic scalar margin on the test interval [6/5,5/4]. -/
theorem renewal_gap_ge (t : ℝ) (ht : 6/5 ≤ t) :
    1/50 ≤ Real.exp (t-1)-t := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ t-1 by linarith)
  nlinarith [sq_nonneg (t-6/5)]

/-- A difference of squared norms yields a norm separation. -/
theorem norm_gap (x y : ℝ) (hx : 0 ≤ x) (_hy : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (h : 1/50 ≤ x^2-y^2) :
    1/100 ≤ x-y := by
  by_contra! hb
  have hpos : 0 < x+y := by nlinarith
  have hm := mul_lt_mul_of_pos_right hb hpos
  nlinarith

end SidonTwoFront

#print axioms SidonTwoFront.distinct_gap_upper
#print axioms SidonTwoFront.short_cover_iff
#print axioms SidonTwoFront.window_add
#print axioms SidonTwoFront.profile_add
#print axioms SidonTwoFront.renewal_gap_ge
#print axioms SidonTwoFront.norm_gap
