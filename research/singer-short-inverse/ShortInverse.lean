import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
# Short integral inverse for a cyclic window

The signed Bézout identity LK = M-1 (rather than +1 modulo M)
gives a subtraction-only inverse. In Singer parameters it holds
when C divides q+1, with L=C*q, K=(q+1)/C. No vacancy hypothesis.
-/

namespace Erdos30.ShortWindowInverse
open scoped BigOperators

def window {G : Type*} [AddCommGroup G] (s : G) (L : ℕ)
    (f : G → ℤ) (x : G) : ℤ :=
  ∑ i ∈ Finset.range L, f (x + i • s)

theorem window_add {G : Type*} [AddCommGroup G] (s : G) (n m : ℕ)
    (f : G → ℤ) (x : G) :
    window s (n+m) f x = window s n f x + window s m f (x+n • s) := by
  unfold window
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [add_nsmul]
  congr 1
  abel

theorem window_comm {G : Type*} [AddCommGroup G] (s u : G) (L K : ℕ)
    (f : G → ℤ) (x : G) :
    window s L (window u K f) x = window u K (window s L f) x := by
  unfold window
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  abel

theorem window_blocks {G : Type*} [AddCommGroup G] (s : G) (L K : ℕ)
    (f : G → ℤ) (x : G) :
    window (L • s) K (window s L f) x = window s (K*L) f x := by
  induction K with
  | zero => simp [window]
  | succ K ih =>
    calc
      window (L • s) (K+1) (window s L f) x =
          window (L • s) K (window s L f) x +
            window (L • s) 1 (window s L f) (x+K • (L • s)) :=
        window_add (L • s) K 1 (window s L f) x
      _ = window s (K*L) f x + window s L f (x+(K*L) • s) := by
        have hs : K • (L • s) = (K*L) • s := by
          rw [Nat.mul_comm K L, mul_nsmul]
        rw [ih, hs]
        simp [window]
      _ = window s (K*L+L) f x := (window_add s (K*L) L f x).symm
      _ = window s ((K+1)*L) f x := by rw [Nat.succ_mul]

def shortInverse {G : Type*} [AddCommGroup G] (s : G) (L K : ℕ)
    (k : ℤ) (X : G → ℤ) (t : G) : ℤ :=
  k - window (L • s) K X (t+s)

theorem window_complement {G : Type*} [AddCommGroup G] (s : G) (n : ℕ)
    (f : G → ℤ) (x : G) :
    f x + window s n f (x+s) = window s (1+n) f x := by
  rw [window_add]
  simp [window]

/-- Exact right inverse assuming the full cycle has the specified mass.
The only size identity needed is 1+K*L=M. -/
theorem short_right_inverse {G : Type*} [AddCommGroup G] (s : G)
    (L K M : ℕ) (k : ℤ) (X : G → ℤ)
    (hM : 1+K*L=M) (hfull : ∀ x, window s M X x = (L : ℤ)*k) :
    ∀ t, window s L (shortInverse s L K k X) t = X t := by
  intro t
  have hsplit : window s L (shortInverse s L K k X) t =
      (L : ℤ)*k - window s L (window (L • s) K X) (t+s) := by
    change (∑ i ∈ Finset.range L, (k - window (L • s) K X (t+i • s+s))) =
      (L : ℤ)*k - (∑ i ∈ Finset.range L, window (L • s) K X (t+s+i • s))
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    abel
  rw [hsplit, window_comm, window_blocks]
  have h := window_complement s (K*L) X t
  rw [hM, hfull] at h
  linarith

/-- Exact left inverse on a genuine incidence vector of given mass. -/
theorem short_left_inverse {G : Type*} [AddCommGroup G] (s : G)
    (L K M : ℕ) (k : ℤ) (a : G → ℤ)
    (hM : 1+K*L=M) (hfull : ∀ x, window s M a x = k) :
    ∀ t, shortInverse s L K k (window s L a) t = a t := by
  intro t
  unfold shortInverse
  rw [window_blocks]
  have h := window_complement s (K*L) a t
  rw [hM, hfull] at h
  linarith

/-- Binary incidence is exactly a two-level condition on the short
arithmetic-progression sum. -/
theorem binary_iff_dual {G : Type*} [AddCommGroup G] (s : G) (L K : ℕ)
    (k : ℤ) (X : G → ℤ) (t : G) :
    (shortInverse s L K k X t = 0 ∨ shortInverse s L K k X t = 1) ↔
      (window (L • s) K X (t+s) = k ∨
       window (L • s) K X (t+s) = k-1) := by
  unfold shortInverse
  omega

/-- Factorized Singer parameters, expressed without truncated division. -/
theorem singer_product (q C K : ℕ) (h : C*K=q+1) :
    1+K*(C*q)=q^2+q+1 := by
  calc
    1+K*(C*q) = 1+(C*K)*q := by ring
    _ = q^2+q+1 := by rw [h]; ring

/-- Actual cyclic enumeration, not an assumption about a profile. -/
theorem zmod_full_window (M : ℕ) [NeZero M] (f : ZMod M → ℤ) (t : ZMod M) :
    window (1 : ZMod M) M f t = ∑ x : ZMod M, f x := by
  classical
  unfold window
  simp only [nsmul_eq_mul, mul_one]
  refine Finset.sum_bij (fun i _ => t+(i : ZMod M)) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_univ _
  · intro i hi j hj h
    have h' : (i : ZMod M) = (j : ZMod M) := add_left_cancel h
    have hv := congrArg ZMod.val h'
    rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] at hv
    exact hv
  · intro x hx
    refine ⟨(x-t).val, Finset.mem_range.mpr (ZMod.val_lt _), ?_⟩
    rw [ZMod.natCast_zmod_val]
    abel
  · intro i hi
    rfl

/-- The short inverse is a literal cyclic integer preimage whenever the
total mass equals L*k. No rational solution or positivity assumed. -/
theorem cyclic_right_inverse (M L K : ℕ) [NeZero M] (k : ℤ)
    (X : ZMod M → ℤ) (hM : 1+K*L=M)
    (hmass : ∑ t : ZMod M, X t = (L : ℤ)*k) :
    ∀ t, window (1 : ZMod M) L
      (shortInverse 1 L K k X) t = X t := by
  apply short_right_inverse 1 L K M k X hM
  intro x
  rw [zmod_full_window, hmass]

/-- The exact integer binary transport: under the short dual condition
the reconstructed preimage is a genuine incidence vector. -/
theorem cyclic_binary_preimage (M L K : ℕ) [NeZero M] (k : ℤ)
    (X : ZMod M → ℤ) (hM : 1+K*L=M)
    (hmass : ∑ t : ZMod M, X t = (L : ℤ)*k)
    (hdual : ∀ t : ZMod M,
      window (L • (1 : ZMod M)) K X (t+1) = k ∨
      window (L • (1 : ZMod M)) K X (t+1) = k-1) :
    ∃ a : ZMod M → ℤ, (∀ t, a t=0 ∨ a t=1) ∧
      ∀ t, window (1 : ZMod M) L a t = X t := by
  refine ⟨shortInverse 1 L K k X, ?_, cyclic_right_inverse M L K k X hM hmass⟩
  intro t
  exact (binary_iff_dual 1 L K k X t).mpr (hdual t)

#print axioms Erdos30.ShortWindowInverse.window_add
#print axioms Erdos30.ShortWindowInverse.window_comm
#print axioms Erdos30.ShortWindowInverse.window_blocks
#print axioms Erdos30.ShortWindowInverse.window_complement
#print axioms Erdos30.ShortWindowInverse.short_right_inverse
#print axioms Erdos30.ShortWindowInverse.short_left_inverse
#print axioms Erdos30.ShortWindowInverse.binary_iff_dual
#print axioms Erdos30.ShortWindowInverse.singer_product
#print axioms Erdos30.ShortWindowInverse.zmod_full_window
#print axioms Erdos30.ShortWindowInverse.cyclic_right_inverse
#print axioms Erdos30.ShortWindowInverse.cyclic_binary_preimage

end Erdos30.ShortWindowInverse
