import Mathlib

open Finset BigOperators

namespace SidonBothFront

def reflect (m : ℤ) (D : Finset ℤ) : Finset ℤ := D.image (fun d => m-d)
def doubles (m : ℤ) (D : Finset ℤ) : Finset ℤ := D ∩ reflect m D
def holes (m : ℤ) (D : Finset ℤ) : Finset ℤ :=
  (Icc 1 (m-1)) \ (D ∪ reflect m D)

theorem reflect_card (m : ℤ) (D : Finset ℤ) : (reflect m D).card = D.card := by
  exact card_image_of_injective _ (by intro x y h; change m-x=m-y at h; omega)

theorem reflect_subset {m : ℤ} {D : Finset ℤ} (hD : D ⊆ Icc 1 (m-1)) :
    reflect m D ⊆ Icc 1 (m-1) := by
  intro d hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
  have h := mem_Icc.mp (hD hx)
  exact mem_Icc.mpr ⟨by omega,by omega⟩

/-- At the perfect-set period, every double residue is matched by a hole
    in total cardinality. The statement uses actual positive differences. -/
theorem holes_card_eq_doubles {m : ℤ} {D : Finset ℤ}
    (hD : D ⊆ Icc 1 (m-1)) (hc : 2*D.card = (Icc 1 (m-1)).card) :
    (holes m D).card = (doubles m D).card := by
  have hR := reflect_subset hD
  have hU : D ∪ reflect m D ⊆ Icc 1 (m-1) := union_subset hD hR
  have hsum := card_union_add_card_inter D (reflect m D)
  rw [reflect_card] at hsum
  unfold holes doubles
  rw [card_sdiff_of_subset hU]
  omega

/-- The exact signed charge in a chosen test kernel: a double costs +1,
    an empty residue costs -1, and singleton residues cost zero. -/
theorem charge_identity {m : ℤ} {D : Finset ℤ}
    (hD : D ⊆ Icc 1 (m-1)) (w : ℤ → ℝ) :
    ∑ d ∈ Icc 1 (m-1),
      w d * ((if d ∈ D then (1:ℝ) else 0) +
        (if d ∈ reflect m D then 1 else 0) - 1)
    = (∑ d ∈ doubles m D, w d) - ∑ d ∈ holes m D, w d := by
  classical
  have hR := reflect_subset hD
  have hds : doubles m D ⊆ Icc 1 (m-1) :=
    fun _ hd => hD (mem_inter.mp hd).1
  have hhs : holes m D ⊆ Icc 1 (m-1) := sdiff_subset
  have hdf : (Icc 1 (m-1)).filter (fun d => d ∈ doubles m D) = doubles m D := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hds h,h⟩⟩
  have hhf : (Icc 1 (m-1)).filter (fun d => d ∈ holes m D) = holes m D := by
    ext d
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hhs h,h⟩⟩
  rw [← hdf, ← hhf, sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases h1 : d ∈ D <;> by_cases h2 : d ∈ reflect m D <;>
    simp [doubles,holes,hd,h1,h2]

/-- Actual positive integer difference ownership maps to one or two
    residue owners, never three, provided the interval fits the period. -/
theorem residue_cases {a b m d z : ℤ} (ha : 0 ≤ a ∧ a < m)
    (hb : 0 ≤ b ∧ b < m) (hd : 1 ≤ d ∧ d < m)
    (he : b-a=d+z*m) : b-a=d ∨ b-a=d-m := by
  have hm : 0 ≤ m := by omega
  by_cases h0 : z=0
  · left; simpa [h0] using he
  by_cases h1 : z = -1
  · right
    rw [h1] at he
    linarith
  by_cases hp : 0 < z
  · have hle : m ≤ z*m := by
      calc m = 1*m := by ring
           _ ≤ z*m := mul_le_mul_of_nonneg_right (by omega) hm
    omega
  · have hle : z*m ≤ -2*m := mul_le_mul_of_nonneg_right (by omega) hm
    omega

/-- Weighted square-root tangent: excess Fourier amplitude requires a
    signed excess of Fourier power on the SAME test weights. -/
theorem weighted_tangent {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (b : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    2*b*((∑ i ∈ s, w i*x i)-b*(∑ i ∈ s,w i))
       ≤ ∑ i ∈ s, w i*(x i^2-b^2) := by
  have h : ∀ i ∈ s, 2*b*(w i*x i-b*w i) ≤ w i*(x i^2-b^2) := by
    intro i hi
    have h₁ := mul_nonneg (hw i hi) (sq_nonneg (x i-b))
    nlinarith
  have hh := sum_le_sum h
  simpa only [← mul_sum, sum_sub_distrib] using hh

/-- Integer-valued occupancy has a cubic minorant for the empty-window
    indicator, stronger than ordinary order-three Bonferroni. -/
theorem cubic_minorant (a x : ℕ) (_ha : 1 ≤ a) :
    (1-(x:ℝ))*((x:ℝ)-a)*((x:ℝ)-a-1)
       ≤ if x=0 then (a:ℝ)*((a:ℝ)+1) else 0 := by
  by_cases hx : x=0
  · simp [hx]
    nlinarith
  rw [ite_eq_right hx]
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  have hp : 0 ≤ ((x:ℝ)-a)*((x:ℝ)-a-1) := by
    by_cases h : x ≤ a
    · have h' : (x:ℝ) ≤ a := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have h' : (a:ℝ)+1 ≤ x := by exact_mod_cast (show a+1≤x by omega)
      exact mul_nonneg (by linarith) (by linarith)
  have hh := mul_nonpos_of_nonpos_of_nonneg (show 1-(x:ℝ) ≤ 0 by linarith) hp
  nlinarith

/-- Exact averaged empty-window certificate at a=3. No independence
    hypothesis, and applies to any finite ensemble of integer counts. -/
theorem empty_window_budget {ι : Type*} (s : Finset ι) (X : ι → ℕ) :
    12*(s.card:ℝ) - 12*(∑ i ∈ s,(X i:ℝ)) +
      5*(∑ i ∈ s,(X i:ℝ)*((X i:ℝ)-1)) -
      (∑ i ∈ s,(X i:ℝ)*((X i:ℝ)-1)*((X i:ℝ)-2))
       ≤ 12*((s.filter (fun i => X i=0)).card:ℝ) := by
  classical
  have h : ∀ i ∈ s,
      12-12*(X i:ℝ)+5*((X i:ℝ)*((X i:ℝ)-1))-
        (X i:ℝ)*((X i:ℝ)-1)*((X i:ℝ)-2)
       ≤ if X i=0 then (12:ℝ) else 0 := by
    intro i _
    have h₁ := cubic_minorant 3 (X i) (by decide)
    norm_num at h₁
    nlinarith
  have hh := sum_le_sum h
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_const,
    nsmul_eq_mul,← mul_sum,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hh
  linarith

/-- A finite certificate with margin at mean 1.9. -/
theorem empty_from_moments (mu f2 f3 p0 : ℝ)
    (h : 12-12*mu+5*f2-f3 ≤ 12*p0)
    (hmu : mu ≤ 191/100) (h2 : 36/10 ≤ f2) (h3 : f3 ≤ 7) :
    0 < p0 := by linarith

/-- The cyclic cosine bound with collision fraction 1/64 still beats
    the general smoothing ceiling, checked by exact rational arithmetic. -/
theorem collision_margin : (928/1000:ℝ)^2*(1+2/64) < 8/9 := by norm_num

end SidonBothFront
#print axioms SidonBothFront.holes_card_eq_doubles
#print axioms SidonBothFront.charge_identity
#print axioms SidonBothFront.residue_cases
#print axioms SidonBothFront.weighted_tangent
#print axioms SidonBothFront.cubic_minorant
#print axioms SidonBothFront.empty_window_budget
#print axioms SidonBothFront.empty_from_moments
#print axioms SidonBothFront.collision_margin
