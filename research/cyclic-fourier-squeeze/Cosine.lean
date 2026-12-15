import Mathlib

namespace SidonCosineGap

/-- Chord error of a rational resolvent, the exact algebra behind the
    compact cosine window's negative-lobe bound. -/
theorem secant_error (a z : ℝ) (ha : 1 < a) (hz : z ≤ 1) :
    (1-z)/a+z*(a/(a^2-1))-a/(a^2-z) =
      z*(1-z)/(a*(a^2-1)*(a^2-z)) := by
  have h0 : 0 < a := by linarith
  have h1 : 0 < a^2-1 := by nlinarith [mul_pos (show 0 < a-1 by linarith) (show 0 < a+1 by linarith)]
  have h2 : 0 < a^2-z := by linarith
  field_simp [ne_of_gt h0, ne_of_gt h1, ne_of_gt h2]
  ring

/-- The even combination of the two reciprocal denominators is convex
    in the squared offset, in the exact chord form needed for integration. -/
theorem paired_secant (a b z : ℝ) (ha : 1 < a) (hab : a ≤ b)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    a/(a^2-z)-b/(b^2-z) ≤
      (1-z)*(1/a-1/b)+z*(a/(a^2-1)-b/(b^2-1)) := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have ha0 : 0 < a := by linarith
  have ha1 : 0 < a^2-1 := by nlinarith [mul_pos (show 0 < a-1 by linarith) (show 0 < a+1 by linarith)]
  have ha2 : 0 < a^2-z := by linarith
  have hsq : a^2 ≤ b^2 := pow_le_pow_left₀ ha0.le hab 2
  have hden1 : a*(a^2-1) ≤ b*(b^2-1) :=
    mul_le_mul hab (by linarith) ha1.le (by linarith)
  have hden : a*(a^2-1)*(a^2-z) ≤ b*(b^2-1)*(b^2-z) :=
    mul_le_mul hden1 (by linarith) ha2.le
      (mul_nonneg (by linarith : 0 ≤ b) (by linarith : 0 ≤ b^2-1))
  have hfrac := div_le_div_of_nonneg_left
    (mul_nonneg hz0 (by linarith : 0 ≤ 1-z))
    (show 0 < a*(a^2-1)*(a^2-z) by positivity) hden
  have e1 := secant_error a z ha hz1
  have e2 := secant_error b z hb hz1
  linarith [show (1-z)*(1/a-1/b) = (1-z)/a-(1-z)/b by ring,
    show z*(a/(a^2-1)-b/(b^2-1)) = z*(a/(a^2-1))-z*(b/(b^2-1)) by ring]

/-- The exact scalar inequality consuming the cosine integral identities.
    No numerical quadrature, solver or extra axiom. -/
theorem cosine_constant_lt :
    Real.pi/4 + 2/Real.pi *
      ((8/Real.pi^2)*(1-Real.pi/4)+(1-8/Real.pi^2)/4) < (928/1000 : ℝ) := by
  have hp : (157/50 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d2]
  have hp' : Real.pi ≤ (22/7 : ℝ) := by linarith [Real.pi_lt_d20]
  have hp0 : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < Real.pi^2 := by positivity
  have h8 : 8 ≤ Real.pi^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ Real.pi+157/50 by positivity)]
  have h10 : Real.pi^2 ≤ 10 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 22/7+Real.pi by positivity)]
  let θ : ℝ := 1-8/Real.pi^2
  have ht0 : 0 ≤ θ := by
    have h := (div_le_iff₀ hsq).mpr (show (8:ℝ) ≤ 1*Real.pi^2 by linarith)
    dsimp [θ]
    linarith
  have ht1 : θ ≤ 1/5 := by
    have h := (le_div_iff₀ hsq).mpr (show (4/5:ℝ)*Real.pi^2 ≤ 8 by nlinarith)
    dsimp [θ]
    linarith
  have havg : (1-θ)*(1-Real.pi/4)+θ/4 ≤ (111/500:ℝ) := by
    have h1 : 1-Real.pi/4 ≤ (43/200:ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1-θ by linarith)
    nlinarith
  have havg' : (8/Real.pi^2)*(1-Real.pi/4)+(1-8/Real.pi^2)/4 ≤ (111/500:ℝ) := by
    calc
      _ = (1-θ)*(1-Real.pi/4)+θ/4 := by dsimp [θ]; ring
      _ ≤ _ := havg
  have hmul := mul_le_mul_of_nonneg_left havg' (show 0 ≤ 2/Real.pi by positivity)
  have hdiv : (111/250:ℝ)/Real.pi ≤ (111/250:ℝ)/(157/50) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp
  have he : 2/Real.pi*(111/500:ℝ) = (111/250:ℝ)/Real.pi := by ring
  rw [he] at hmul
  linarith

end SidonCosineGap

#print axioms SidonCosineGap.secant_error
#print axioms SidonCosineGap.paired_secant
#print axioms SidonCosineGap.cosine_constant_lt
