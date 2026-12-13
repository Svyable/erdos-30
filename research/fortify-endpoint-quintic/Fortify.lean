import Mathlib

open Finset BigOperators

namespace SidonFortify

def SumUnique (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def posPairs (A : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2)

def lag (p : ℤ × ℤ) : ℤ := p.2-p.1
def wrap (m : ℤ) (p : ℤ × ℤ) : ℤ := m-lag p

def posDiff (A : Finset ℤ) : Finset ℤ := (posPairs A).image lag

def wrapPairs (A : Finset ℤ) (m T : ℤ) : Finset (ℤ × ℤ) :=
  (posPairs A).filter (fun p => 1 ≤ wrap m p ∧ wrap m p ≤ T)

def shortHoles (A : Finset ℤ) (T : ℤ) : Finset ℤ := Icc 1 T \ posDiff A

def charge (A : Finset ℤ) (m d : ℤ) : ℝ :=
  (if d ∈ posDiff A then 1 else 0) +
  (if m-d ∈ posDiff A then 1 else 0) - 1

theorem lag_inj {A : Finset ℤ} (hA : SumUnique A) :
    Set.InjOn lag (posPairs A : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have hp' := mem_filter.mp (show p ∈ posPairs A from hp)
  have hq' := mem_filter.mp (show q ∈ posPairs A from hq)
  have hpp := mem_product.mp hp'.1
  have hqq := mem_product.mp hq'.1
  have hl : p.1 < p.2 := hp'.2
  have hr : q.1 < q.2 := hq'.2
  unfold lag at he
  rcases hA _ hpp.2 _ hqq.1 _ hqq.2 _ hpp.1 (by omega) with h | h
  · exact Prod.ext h.2.symm h.1
  · omega

theorem wrap_inj {A : Finset ℤ} (hA : SumUnique A) (m T : ℤ) :
    Set.InjOn (wrap m) (wrapPairs A m T : Set (ℤ × ℤ)) := by
  intro p hp q hq he
  have hp' := (mem_filter.mp (show p ∈ wrapPairs A m T from hp)).1
  have hq' := (mem_filter.mp (show q ∈ wrapPairs A m T from hq)).1
  apply lag_inj hA hp' hq'
  unfold wrap at he
  omega

theorem wrap_image (A : Finset ℤ) (m T : ℤ) :
    (wrapPairs A m T).image (wrap m) =
      (Icc 1 T).filter (fun d => m-d ∈ posDiff A) := by
  ext d
  constructor
  · intro hd
    obtain ⟨p,hp,he⟩ := mem_image.mp hd
    have hp' := mem_filter.mp hp
    have hlo := hp'.2.1
    have hhi := hp'.2.2
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
    apply mem_image.mpr
    refine ⟨p,hp'.1,?_⟩
    unfold wrap at he
    omega
  · intro hd
    obtain ⟨hi,hmem⟩ := mem_filter.mp hd
    obtain ⟨p,hp,he⟩ := mem_image.mp hmem
    have hh := mem_Icc.mp hi
    have hw : wrap m p = d := by unfold wrap; omega
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,by omega,by omega⟩,hw⟩

/-- Exact charge decomposition at every lag cutoff, for arbitrary signed
    weights. Reflected lag supply uses the actual unique pair owners. -/
theorem local_charge (A : Finset ℤ) (m T : ℤ) (w : ℤ → ℝ)
    (hA : SumUnique A) :
    ∑ d ∈ Icc 1 T, w d * charge A m d =
      (∑ p ∈ wrapPairs A m T, w (wrap m p)) -
      ∑ d ∈ shortHoles A T, w d := by
  classical
  have hwrap := wrap_image A m T
  have hholes : shortHoles A T = (Icc 1 T).filter (fun d => d ∉ posDiff A) := by
    ext d
    simp [shortHoles]
  rw [← sum_image (wrap_inj hA m T),hwrap,hholes,sum_filter,sum_filter,← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases h1 : d ∈ posDiff A <;> by_cases h2 : m-d ∈ posDiff A <;>
    simp [charge,h1,h2]

def leftStrip (A : Finset ℤ) (W : ℤ) : Finset ℤ := A.filter (fun a => a ≤ W)
def rightStrip (A : Finset ℤ) (n W : ℤ) : Finset ℤ :=
  A.filter (fun b => n-W ≤ b)

/-- A reflected short residue can only be owned by a long cross pair
    in the two endpoint strips. No diameter-comparability assumption. -/
theorem wrap_endpoint {A : Finset ℤ} {m n T : ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    {p : ℤ × ℤ} (hp : p ∈ wrapPairs A m T) :
    p.1 ∈ leftStrip A (T-(m-n)) ∧
    p.2 ∈ rightStrip A n (T-(m-n)) := by
  have hp' := mem_filter.mp hp
  have hpp := mem_product.mp (mem_filter.mp hp'.1).1
  have ha := hA _ hpp.1
  have hb := hA _ hpp.2
  have hw := hp'.2.2
  unfold wrap lag at hw
  exact ⟨mem_filter.mpr ⟨hpp.1,by omega⟩,mem_filter.mpr ⟨hpp.2,by omega⟩⟩

/-- Exact finite endpoint convolution, restricted to the specified
    short-lag window. The cutoff T<m makes the owner orientation automatic. -/
theorem wrap_pairs_endpoint (A : Finset ℤ) (m n T : ℤ) (hT : T < m)
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n) :
    wrapPairs A m T =
      ((leftStrip A (T-(m-n))) ×ˢ (rightStrip A n (T-(m-n)))).filter
        (fun p => 1 ≤ (m-n)+p.1+(n-p.2) ∧ (m-n)+p.1+(n-p.2) ≤ T) := by
  ext p
  constructor
  · intro hp
    have h := wrap_endpoint hA hp
    have hw := (mem_filter.mp hp).2
    unfold wrap lag at hw
    exact mem_filter.mpr ⟨mem_product.mpr h,by omega,by omega⟩
  · intro hp
    obtain ⟨hmem,hw⟩ := mem_filter.mp hp
    obtain ⟨hl,hr⟩ := mem_product.mp hmem
    have ha := (mem_filter.mp hl).1
    have hb := (mem_filter.mp hr).1
    have hlt : p.1 < p.2 := by omega
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hlt⟩,?_⟩
    unfold wrap lag
    omega

theorem endpoint_charge (A : Finset ℤ) (m n T : ℤ) (w : ℤ → ℝ)
    (hT : T < m) (hA : SumUnique A)
    (hbound : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n) :
    ∑ d ∈ Icc 1 T, w d * charge A m d =
      (∑ p ∈ ((leftStrip A (T-(m-n))) ×ˢ
          (rightStrip A n (T-(m-n)))).filter
          (fun p => 1 ≤ (m-n)+p.1+(n-p.2) ∧ (m-n)+p.1+(n-p.2) ≤ T),
        w ((m-n)+p.1+(n-p.2))) - ∑ d ∈ shortHoles A T, w d := by
  rw [local_charge A m T w hA,wrap_pairs_endpoint A m n T hT hbound]
  congr 1
  apply sum_congr rfl
  intro p _
  congr 1
  unfold wrap lag
  ring

/-- Below the artificial wrap gap, only true missing differences can
    contribute to the signed ledger. -/
theorem charge_before_gap (A : Finset ℤ) (m n T : ℤ) (w : ℤ → ℝ)
    (hA : SumUnique A) (hbound : ∀ a ∈ A, 0 ≤ a ∧ a ≤ n)
    (hT : T < m-n) :
    ∑ d ∈ Icc 1 T, w d * charge A m d = -∑ d ∈ shortHoles A T, w d := by
  rw [local_charge A m T w hA]
  have he : wrapPairs A m T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hp' := mem_filter.mp hp
    have hpp := mem_product.mp (mem_filter.mp hp'.1).1
    have ha := hbound _ hpp.1
    have hb := hbound _ hpp.2
    have hw := hp'.2.2
    unfold wrap lag at hw
    omega
  simp [he]

theorem charge_reflection (A : Finset ℤ) (m d : ℤ) :
    charge A m (m-d) = charge A m d := by
  unfold charge
  rw [show m-(m-d)=d by ring]
  ring

/-- The full odd-period ledger equals twice the positive half-ledger
    for any symmetric real kernel, with no boundary alias. -/
theorem fold_charge (A : Finset ℤ) (T : ℤ) (w : ℤ → ℝ)
    (_hT : 0 ≤ T) (hw : ∀ d, w (2*T+1-d) = w d) :
    ∑ d ∈ Icc 1 (2*T), w d * charge A (2*T+1) d =
      2 * ∑ d ∈ Icc 1 T, w d * charge A (2*T+1) d := by
  classical
  let I := Icc (1:ℤ) T
  let f : ℤ → ℤ := fun d => 2*T+1-d
  let J := I.image f
  have hi : Set.InjOn f (I : Set ℤ) := by
    intro x hx y hy h
    change 2*T+1-x=2*T+1-y at h
    omega
  have hu : I ∪ J = Icc 1 (2*T) := by
    ext d
    constructor
    · intro hd
      rcases mem_union.mp hd with h | h
      · have h' := mem_Icc.mp h
        exact mem_Icc.mpr ⟨by omega,by omega⟩
      · obtain ⟨x,hx,he⟩ := mem_image.mp h
        have h' := mem_Icc.mp hx
        change 2*T+1-x=d at he
        exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro hd
      have h := mem_Icc.mp hd
      by_cases hle : d ≤ T
      · exact mem_union_left _ (mem_Icc.mpr ⟨h.1,hle⟩)
      · apply mem_union_right _
        exact mem_image.mpr ⟨2*T+1-d,mem_Icc.mpr ⟨by omega,by omega⟩,by dsimp [f]; ring⟩
  have hd : Disjoint I J := by
    rw [disjoint_left]
    intro d h1 h2
    have hh := mem_Icc.mp h1
    obtain ⟨x,hx,he⟩ := mem_image.mp h2
    have hh' := mem_Icc.mp hx
    change 2*T+1-x=d at he
    omega
  rw [← hu,sum_union hd]
  have hj : (∑ d ∈ J, w d * charge A (2*T+1) d) =
      ∑ d ∈ I, w d * charge A (2*T+1) d := by
    rw [show J=I.image f by rfl,sum_image hi]
    apply sum_congr rfl
    intro d _
    dsimp [f]
    rw [hw,charge_reflection]
  rw [hj]
  ring

/-- Complete symmetric charge in terms of the actual reflected long-pair
    owners and ordinary short holes. -/
theorem folded_local_charge (A : Finset ℤ) (T : ℤ) (w : ℤ → ℝ)
    (hT : 0 ≤ T) (hw : ∀ d, w (2*T+1-d) = w d) (hA : SumUnique A) :
    ∑ d ∈ Icc 1 (2*T), w d * charge A (2*T+1) d =
      2 * ((∑ p ∈ wrapPairs A (2*T+1) T, w (wrap (2*T+1) p)) -
      ∑ d ∈ shortHoles A T, w d) := by
  rw [fold_charge A T w hT hw, local_charge A (2*T+1) T w hA]

/-- Adjacent integer roots give a nonnegative factor, allowing
    a degree-five empty-window minorant without probabilistic assumptions. -/
theorem adjacent_nonneg (a x : ℕ) :
    0 ≤ ((x:ℝ)-a)*((x:ℝ)-a-1) := by
  by_cases h : x ≤ a
  · have h' : (x:ℝ) ≤ a := by exact_mod_cast h
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  · have h' : (a:ℝ)+1 ≤ x := by exact_mod_cast (show a+1≤x by omega)
    exact mul_nonneg (by linarith) (by linarith)

theorem quintic_minorant (x : ℕ) :
    (1-(x:ℝ))*(((x:ℝ)-3)*((x:ℝ)-4))*(((x:ℝ)-7)*((x:ℝ)-8))
       ≤ if x=0 then (672:ℝ) else 0 := by
  by_cases hx : x=0
  · norm_num [hx]
  rw [ite_eq_right hx]
  have hx1 : (1:ℝ) ≤ x := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hx
  have h3 := adjacent_nonneg 3 x
  have h7 := adjacent_nonneg 7 x
  have h3' : 0 ≤ ((x:ℝ)-3)*((x:ℝ)-4) := by
    norm_num at h3
    nlinarith [h3]
  have h7' : 0 ≤ ((x:ℝ)-7)*((x:ℝ)-8) := by
    norm_num at h7
    nlinarith [h7]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) h3') h7'

def fall (x : ℝ) (r : ℕ) : ℝ := ∏ j ∈ range r, (x-j)

theorem quintic_falling (x : ℝ) :
    (1-x)*((x-3)*(x-4))*((x-7)*(x-8)) =
      672-672*fall x 1+306*fall x 2-82*fall x 3+13*fall x 4-fall x 5 := by
  simp [fall,prod_range_succ]
  ring

def moment {ι : Type*} (s : Finset ι) (X : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ i ∈ s, fall (X i : ℝ) r

theorem quintic_window_budget {ι : Type*} (s : Finset ι) (X : ι → ℕ) :
    672*(s.card:ℝ)-672*moment s X 1+306*moment s X 2-
      82*moment s X 3+13*moment s X 4-moment s X 5
      ≤ 672*((s.filter (fun i => X i=0)).card:ℝ) := by
  classical
  have h : ∀ i ∈ s,
      672-672*fall (X i:ℝ) 1+306*fall (X i:ℝ) 2-82*fall (X i:ℝ) 3+
        13*fall (X i:ℝ) 4-fall (X i:ℝ) 5
      ≤ if X i=0 then (672:ℝ) else 0 := by
    intro i _
    rw [← quintic_falling]
    exact quintic_minorant (X i)
  have hh := sum_le_sum h
  rw [sum_sub_distrib,sum_add_distrib,sum_sub_distrib,sum_add_distrib,
    sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at hh
  unfold moment
  linarith

/-- At mean three, these one-sided moment estimates certify at least
    1/200 of the windows are empty. -/
theorem empty_at_three (mu f2 f3 f4 f5 p0 : ℝ)
    (h : 672-672*mu+306*f2-82*f3+13*f4-f5 ≤ 672*p0)
    (h1 : mu ≤ 3001/1000) (h2 : 8999/1000 ≤ f2)
    (h3 : f3 ≤ 2701/100) (h4 : 8099/100 ≤ f4) (h5 : f5 ≤ 24301/100) :
    1/200 ≤ p0 := by linarith

end SidonFortify

#print axioms SidonFortify.lag_inj
#print axioms SidonFortify.local_charge
#print axioms SidonFortify.wrap_endpoint
#print axioms SidonFortify.wrap_pairs_endpoint
#print axioms SidonFortify.endpoint_charge
#print axioms SidonFortify.charge_before_gap
#print axioms SidonFortify.fold_charge
#print axioms SidonFortify.folded_local_charge
#print axioms SidonFortify.quintic_minorant
#print axioms SidonFortify.quintic_falling
#print axioms SidonFortify.quintic_window_budget
#print axioms SidonFortify.empty_at_three
