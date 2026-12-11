import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Algebra of the exact tent correction. The autocorrelation identities
and convolution estimate are hypotheses here, not certified by this file. -/
namespace ExactTentGap

/-- The normalized shift loss admits a uniform improvement over the quadratic
bound, with a small additive error. p = 1/Q, z = h/T, e = 1/T. -/
theorem correction (p z e d : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (hz : 0 ≤ z)
    (he : 0 ≤ e) (hez : e ≤ z) (hep : 6 * e ≤ p)
    (hsmall : z ≤ 1 → d ≤ z^2 - (z^3 - z*e^2)/2)
    (hlarge : 1 ≤ z → d ≤ 3/4) :
    d ≤ (1-p/8)*z^2 + p^3/72 := by
  have hp3 : 0 ≤ p^3 := pow_nonneg hp 3
  by_cases hz1 : z ≤ 1
  · have hd := hsmall hz1
    by_cases hzsmall : z ≤ p/3
    · have hs : e^2 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hez) (show 0 ≤ z+e by linarith)]
      have hs' := mul_le_mul_of_nonneg_left hs hz
      have hb : z^2 ≤ (p/3)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hzsmall) (show 0 ≤ p/3+z by linarith)]
      have hb' := mul_le_mul_of_nonneg_left hb hp
      nlinarith only [hd, hs', hb']
    · have hzbig : p/3 ≤ z := by linarith
      have hehalf : e ≤ z/2 := by linarith
      have hs : e^2 ≤ (z/2)^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hehalf) (show 0 ≤ z/2+e by linarith)]
      have hs' := mul_le_mul_of_nonneg_left hs hz
      have hmul := mul_le_mul_of_nonneg_right hzbig (sq_nonneg z)
      nlinarith only [hd, hs', hmul, hp3]
  · have hzge : 1 ≤ z := by linarith
    have hd := hlarge hzge
    have hzsq : 1 ≤ z^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hzge) (show 0 ≤ z+1 by linarith)]
    have hm := mul_le_mul_of_nonneg_left hzsq (show 0 ≤ 1-p/8 by linarith)
    nlinarith only [hd, hm, hp1, hp3]

theorem moment_factor (p M : ℝ)
    (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hM : M ≤ 1/12+p/400) :
    (1-p/8)*M ≤ 1/12 - 19*p/2400 := by
  have h := mul_le_mul_of_nonneg_left hM (show 0 ≤ 1-p/8 by linarith)
  nlinarith only [h, sq_nonneg p]

/-- The coefficient closes after the three explicit normalized estimates. -/
theorem finish (x p s u v w : ℝ)
    (hp : 0 < p) (hp1 : p ≤ 1) (hs : 6/5 ≤ s)
    (hu : u ≤ s/2 + p/1000)
    (hv : v ≤ s/6 - 19*s*p/1200)
    (hw : w ≤ s*p^2/72)
    (hx : x ≤ u+v+w) :
    x ≤ 2*s/3 - p/1000 := by
  have hp2 : p^2 ≤ p := by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hp1)]
  have hs0 : 0 ≤ s := by linarith
  have hw' := mul_le_mul_of_nonneg_left hp2 hs0
  have hs' := mul_le_mul_of_nonneg_right hs hp.le
  nlinarith only [hu, hv, hw, hx, hw', hs']

#print axioms correction
#print axioms moment_factor
#print axioms finish

end ExactTentGap
