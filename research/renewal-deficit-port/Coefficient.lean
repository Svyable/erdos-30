import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Explicit scalar conversion of the retained renewal deficit

The donor supplies the exact weighted energy and Gram identity;
this independent algebra does not assume the required positive deficit.
A weighted deficit of at least q^2/240 gives coefficient 47/50,
with an explicit additive remainder. Here q=N^(1/4).
-/

namespace RenewalDeficitPort

theorem coefficient_094 (q M k D : ℝ) (hq : 1 ≤ q)
    (hMl : (7071/5000 : ℝ)*q^3 ≤ M)
    (hMh : M ≤ (14143/10000 : ℝ)*q^3)
    (_hk : 0 ≤ k) (hkcap : k ≤ q^2+q+1)
    (hD : q^2/240 ≤ D)
    (henergy : (k*M)^2 ≤
      (q^4+(2/3 : ℝ)*M)*(M^2+(4/3 : ℝ)*k*M+1/3-2*M*D)) :
    k ≤ q^2+(47/50 : ℝ)*q+3 := by
  by_cases hkq : k ≤ q^2
  · linarith
  have hq0 : 0 < q := by linarith
  have hq2 : 1 ≤ q^2 := by nlinarith
  have hq_le : q ≤ q^2 := by nlinarith
  have hq3 : 0 ≤ q^3 := by positivity
  have hq23 : q^2 ≤ q^3 := by
    have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg q)
    nlinarith
  have hMq3 : q^3 ≤ M := by nlinarith
  have hMq2 : q^2 ≤ M := hq23.trans hMq3
  have hM1 : 1 ≤ M := hq2.trans hMq2
  have hM : 0 < M := by linarith
  have hM2 : 0 < M^2 := by positivity
  let x : ℝ := (4/3 : ℝ)*k-q^2/120
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hrel : M^2+(4/3 : ℝ)*k*M+1/3-2*M*D ≤ M^2+M*x+1/3 := by
    have hh := mul_le_mul_of_nonneg_left hD (show 0 ≤ 2*M by positivity)
    dsimp [x]
    linarith only [hh]
  have henergy' := henergy.trans (mul_le_mul_of_nonneg_left hrel
    (show 0 ≤ q^4+(2/3 : ℝ)*M by positivity))
  have hdiv : k^2 ≤ (q^4+(2/3 : ℝ)*M)*(1+x/M+1/(3*M^2)) := by
    apply (mul_le_mul_iff_of_pos_right hM2).mp
    convert henergy' using 1 <;> field_simp
  have hexpand : (q^4+(2/3 : ℝ)*M)*(1+x/M+1/(3*M^2)) =
      q^4+(2/3 : ℝ)*M+(q^4/M)*x+(2/3 : ℝ)*x+
        q^4/(3*M^2)+2/(9*M) := by
    field_simp
    ring
  rw [hexpand] at hdiv
  have hz : q^4/M ≤ (5000/7071 : ℝ)*q := by
    rw [div_le_iff₀ hM]
    have hh := mul_le_mul_of_nonneg_right hMl
      (show 0 ≤ (5000/7071 : ℝ)*q by positivity)
    nlinarith only [hh]
  have hzx := mul_le_mul_of_nonneg_right hz hx
  have hxcap : x ≤ (4/3 : ℝ)*(q^2+q+1)-q^2/120 := by
    dsimp [x]; linarith
  have hxq := mul_le_mul_of_nonneg_left hxcap
      (show 0 ≤ (5000/7071 : ℝ)*q by positivity)
  have hxm : (q^4/M)*x ≤ (5000/7071 : ℝ)*q*
      ((4/3 : ℝ)*(q^2+q+1)-q^2/120) := hzx.trans hxq
  have hxx : (2/3 : ℝ)*x ≤ (8/9 : ℝ)*(q^2+q+1) := by
    dsimp [x]; linarith only [hkcap, sq_nonneg q]
  have hpow : q^4 ≤ M^2 := by
    have hh := mul_le_mul hMq2 hMq2 (sq_nonneg q) (le_of_lt hM)
    nlinarith only [hh]
  have hsmall1 : q^4/(3*M^2) ≤ (1/3 : ℝ) := by
    rw [div_le_iff₀ (show 0 < 3*M^2 by positivity)]
    linarith
  have hsmall2 : 2/(9*M) ≤ (2/9 : ℝ) := by
    rw [div_le_iff₀ (show 0 < 9*M by positivity)]
    linarith
  have hmain : k^2 ≤ q^4+(47/25 : ℝ)*q^3+6*q^2 := by
    have hcubic : ((2/3 : ℝ)*(14143/10000) +
        (5000/7071 : ℝ)*(4/3-1/120))*q^3 ≤ (47/25 : ℝ)*q^3 :=
      mul_le_mul_of_nonneg_right (by norm_num) hq3
    have hrest : (5000/7071 : ℝ)*(4/3)*(q^2+q)+
        (8/9 : ℝ)*(q^2+q+1)+1 ≤ 6*q^2 := by
      linarith only [hq2,hq_le]
    nlinarith only [hdiv,hMh,hxm,hxx,hsmall1,hsmall2,hcubic,hrest]
  have hdiff : 2*q^2*(k-q^2) ≤ 2*q^2*((47/50 : ℝ)*q+3) := by
    nlinarith only [hmain,sq_nonneg (k-q^2)]
  have hpos : 0 < 2*q^2 := by positivity
  have := (mul_le_mul_iff_of_pos_left hpos).mp hdiff
  linarith

/-- The exact, no-double-charging scalar budget. The three nonnegative
terms are weighted missing energy, Gram slack, and dual norm slack. -/
theorem budget_identity (W B P Q K L : ℝ) (hQ : Q=B-L) :
    W*B-K^2 = W*L+(P*Q-K^2)+(W-P)*Q := by
  rw [hQ]
  ring

theorem budget_nonnegative (W B P Q K L : ℝ)
    (hQ : Q=B-L) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hQ0 : 0 ≤ Q) (hP : P ≤ W) (hCS : K^2 ≤ P*Q) :
    0 ≤ W*L ∧ 0 ≤ P*Q-K^2 ∧ 0 ≤ (W-P)*Q ∧
      W*L ≤ W*B-K^2 ∧ P*Q-K^2 ≤ W*B-K^2 := by
  have h1 := mul_nonneg hW hL
  have h2 : 0 ≤ P*Q-K^2 := sub_nonneg.mpr hCS
  have h3 := mul_nonneg (sub_nonneg.mpr hP) hQ0
  have hi := budget_identity W B P Q K L hQ
  exact ⟨h1,h2,h3,by linarith,by linarith⟩

#print axioms RenewalDeficitPort.coefficient_094
#print axioms RenewalDeficitPort.budget_identity
#print axioms RenewalDeficitPort.budget_nonnegative

end RenewalDeficitPort
