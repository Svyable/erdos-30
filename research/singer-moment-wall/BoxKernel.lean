import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
# Cyclic box convolution has zero kernel when the step generates

Written Singer application: G = ZMod M, s = 1, gcd(L,M)=1.
The hypotheses of this module are explicitly the orbit condition and L>0.
No claim is made here that an all-lag autocorrelation witness exists.
-/

namespace Erdos30.SingerMomentWall

open scoped BigOperators

def boxSum {G : Type*} [AddCommGroup G] (s : G) (L : ℕ)
    (f : G → ℤ) (x : G) : ℤ :=
  ∑ j ∈ Finset.range L, f (x + j • s)

/-- If a cyclic box sum vanishes everywhere, its coefficients are periodic
with period L times the step. If that step generates the group, the
coefficients are constant, and L>0 forces the constant to be zero. -/
theorem box_kernel {G : Type*} [AddCommGroup G] (s : G) (L : ℕ)
    (hL : 0 < L) (f : G → ℤ)
    (hreach : ∀ x : G, ∃ k : ℕ, x = k • (L • s))
    (hzero : ∀ x, boxSum s L f x = 0) :
    ∀ x, f x = 0 := by
  have hstep : ∀ x, f (x + L • s) = f x := by
    intro x
    have hz := hzero x
    have hz' := hzero (x+s)
    unfold boxSum at hz hz'
    have hshift : (∑ j ∈ Finset.range L, f (x + (j+1) • s)) = 0 := by
      simpa [succ_nsmul, add_assoc, add_left_comm, add_comm] using hz'
    have hlast := Finset.sum_range_succ (f := fun j : ℕ => f (x+j • s)) L
    have hfirst := Finset.sum_range_succ' (f := fun j : ℕ => f (x+j • s)) L
    simp only [zero_nsmul, add_zero] at hfirst
    linarith
  have hpow : ∀ k : ℕ, f (k • (L • s)) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [succ_nsmul, hstep, ih]
  have hc : ∀ x, f x = f 0 := by
    intro x
    obtain ⟨k,rfl⟩ := hreach x
    exact hpow k
  have hz := hzero 0
  unfold boxSum at hz
  simp only [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hz
  have hLz : (L : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hL)
  have hf0 : f 0 = 0 := (mul_eq_zero.mp hz).resolve_left hLz
  intro x
  exact (hc x).trans hf0

/-- The integer box operator is injective under the same orbit condition. -/
theorem box_injective {G : Type*} [AddCommGroup G] (s : G) (L : ℕ)
    (hL : 0 < L) (hreach : ∀ x : G, ∃ k : ℕ, x = k • (L • s)) :
    Function.Injective (boxSum s L) := by
  intro f g heq
  have hz : ∀ x, boxSum s L (fun y => f y-g y) x = 0 := by
    intro x
    unfold boxSum
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun heq x)
  funext x
  exact sub_eq_zero.mp (box_kernel s L hL (fun y => f y-g y) hreach hz x)

/-- Equality after two injective box operators implies equality before
either one. This is the cancellation used for all-lag correlations. -/
theorem two_box_cancellation {G : Type*} [AddCommGroup G]
    (s u : G) (L : ℕ) (hL : 0 < L)
    (hs : ∀ x : G, ∃ k : ℕ, x = k • (L • s))
    (hu : ∀ x : G, ∃ k : ℕ, x = k • (L • u))
    (f g : G → ℤ)
    (h : boxSum s L (boxSum u L f) = boxSum s L (boxSum u L g)) :
    f = g :=
  box_injective u L hL hu (box_injective s L hL hs h)

#print axioms Erdos30.SingerMomentWall.box_kernel
#print axioms Erdos30.SingerMomentWall.box_injective
#print axioms Erdos30.SingerMomentWall.two_box_cancellation

end Erdos30.SingerMomentWall
