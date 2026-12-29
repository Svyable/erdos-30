import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single scalar energy gate for genuine perfect difference sets

Signed INTEGER coefficients are essential. For a finite additive group
of order k^2-k+1 and an integer vector of total k>=1, its correlation
energy is at least 2*k^2-k. Equality (or a weak upper bound at that value)
forces a binary vector and all nonzero oriented differences exactly once.
No positivity of the input vector is assumed.
-/

namespace Erdos30.SidonEnergyGate
open scoped BigOperators

def defect (x : ℤ) : ℤ := x^2-x

theorem defect_nonnegative (x : ℤ) : 0 ≤ defect x := by
  unfold defect
  have hx : x≤0 ∨ 1≤x := by omega
  rcases hx with hx | hx
  · have h := mul_nonneg (show 0≤ -x by omega) (show 0≤1-x by omega)
    nlinarith
  · have h := mul_nonneg (show 0≤x by omega) (show 0≤x-1 by omega)
    nlinarith

theorem defect_zero_iff (x : ℤ) : defect x=0 ↔ x=0 ∨ x=1 := by
  unfold defect
  constructor
  · intro h
    have hh : x*(x-1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with hz | ho
    · exact Or.inl hz
    · exact Or.inr (by omega)
  · rintro (rfl | rfl) <;> norm_num

/-- This discrete scalar gate does not assume nonnegative correlations. -/
theorem distinguished_energy_rigidity {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (z : ι) (hz : z∈S) (c : ι → ℤ) (k : ℤ)
    (hk : 1≤k) (hc : k≤c z)
    (hcard : (S.card : ℤ)=k^2-k+1)
    (hmass : ∑ i∈S, c i = k^2)
    (henergy : ∑ i∈S, (c i)^2 ≤ 2*k^2-k) :
    c z=k ∧ ∀ i∈S, i≠z → c i=1 := by
  let T := S.erase z
  have hTnon : 0 ≤ ∑ i∈T, defect (c i) :=
    Finset.sum_nonneg (fun i _ => defect_nonnegative (c i))
  have hsplit : (∑ i∈T, defect (c i)) + defect (c z) =
      ∑ i∈S, defect (c i) := by
    exact Finset.sum_erase_add S _ hz
  have htotal : ∑ i∈S, defect (c i) ≤ k^2-k := by
    simp only [defect, Finset.sum_sub_distrib, hmass]
    linarith
  have hzval : c z=k := by
    by_contra hne
    have hgt : 0<c z-k := by omega
    have hpos : 0<c z+k-1 := by omega
    have hp := mul_pos hgt hpos
    unfold defect at hsplit
    change (∑ i∈T, ((c i)^2-c i)) + ((c z)^2-c z) =
      (∑ i∈S, ((c i)^2-c i)) at hsplit
    have hT' : 0 ≤ ∑ i∈T, ((c i)^2-c i) := hTnon
    have htotal' : ∑ i∈S, ((c i)^2-c i) ≤ k^2-k := htotal
    nlinarith
  have hzero : ∑ i∈T, defect (c i)=0 := by
    rw [hzval] at hsplit
    unfold defect at hsplit
    have hT' : 0 ≤ ∑ i∈T, ((c i)^2-c i) := hTnon
    have htotal' : ∑ i∈S, ((c i)^2-c i) ≤ k^2-k := htotal
    change (∑ i∈T, ((c i)^2-c i))=0
    linarith
  have hbin : ∀ i∈T, c i=0 ∨ c i=1 := by
    intro i hi
    apply (defect_zero_iff _).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => defect_nonnegative (c j))).mp hzero i hi
  have hcardT : (T.card : ℤ)=k^2-k := by
    have h := Finset.card_erase_add_one hz
    change T.card+1=S.card at h
    have h' : (T.card : ℤ)+1=(S.card : ℤ) := by exact_mod_cast h
    linarith
  have hmassT : ∑ i∈T, c i = k^2-k := by
    have hs : (∑ i∈T, c i)+c z=∑ i∈S, c i :=
      Finset.sum_erase_add S _ hz
    rw [hzval, hmass] at hs
    linarith
  have hones : ∑ i∈T, (1-c i)=0 := by
    rw [Finset.sum_sub_distrib]
    simp [hcardT, hmassT]
  have hone_non : ∀ i∈T, 0≤1-c i := by
    intro i hi
    rcases hbin i hi with h | h <;> omega
  refine ⟨hzval, ?_⟩
  intro i hi hne
  have hiT : i∈T := Finset.mem_erase.mpr ⟨hne,hi⟩
  have he := (Finset.sum_eq_zero_iff_of_nonneg hone_non).mp hones i hiT
  omega

def correlation {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G → ℤ) (h : G) : ℤ :=
  ∑ t : G, a t*a (t+h)

theorem shift_sum {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G → ℤ) (t : G) :
    (∑ h : G, a (t+h)) = ∑ h : G, a h := by
  classical
  refine Finset.sum_bij (fun h _ => t+h) ?_ ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_univ _
  · intro h hh u hu he
    exact add_left_cancel he
  · intro x hx
    refine ⟨x-t, Finset.mem_univ _, ?_⟩
    rw [add_comm, sub_add_cancel]
  · intro h hh
    rfl

theorem correlation_mass {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G → ℤ) :
    (∑ h : G, correlation a h)=(∑ t : G, a t)^2 := by
  unfold correlation
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, shift_sum]
  rw [← Finset.sum_mul, pow_two]

/-- One exact scalar bound recognizes a perfect difference set among
ALL integer signed vectors of the correct total and group order. -/
theorem signed_perfect_difference_gate {G : Type*} [Fintype G] [AddCommGroup G]
    (a : G → ℤ) (k : ℤ) (hk : 1≤k)
    (hcard : (Fintype.card G : ℤ)=k^2-k+1)
    (hmass : ∑ t : G, a t=k)
    (henergy : ∑ h : G, (correlation a h)^2 ≤ 2*k^2-k) :
    (∀ t, a t=0 ∨ a t=1) ∧
      correlation a 0=k ∧ ∀ h≠0, correlation a h=1 := by
  classical
  have hdiag : correlation a 0 = ∑ t : G, (a t)^2 := by
    simp [correlation, pow_two]
  have hnon : 0 ≤ ∑ t : G, defect (a t) :=
    Finset.sum_nonneg (fun t _ => defect_nonnegative (a t))
  have hc : k ≤ correlation a 0 := by
    rw [hdiag]
    simp only [defect, Finset.sum_sub_distrib, hmass] at hnon
    omega
  have hcm : ∑ h : G, correlation a h=k^2 := by
    rw [correlation_mass, hmass]
  have hrig := distinguished_energy_rigidity (Finset.univ : Finset G)
    0 (Finset.mem_univ _) (correlation a) k hk hc
    (by simpa using hcard) hcm henergy
  have ha : ∑ t : G, defect (a t)=0 := by
    have hsq := hrig.1
    rw [hdiag] at hsq
    simp only [defect, Finset.sum_sub_distrib, hmass, hsq, sub_self]
  refine ⟨?_, hrig.1, ?_⟩
  · intro t
    apply (defect_zero_iff _).mp
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => defect_nonnegative (a j))).mp ha t (Finset.mem_univ _)
  · intro h hh
    exact hrig.2 h (Finset.mem_univ _) hh

#print axioms Erdos30.SidonEnergyGate.defect_nonnegative
#print axioms Erdos30.SidonEnergyGate.defect_zero_iff
#print axioms Erdos30.SidonEnergyGate.distinguished_energy_rigidity
#print axioms Erdos30.SidonEnergyGate.shift_sum
#print axioms Erdos30.SidonEnergyGate.correlation_mass
#print axioms Erdos30.SidonEnergyGate.signed_perfect_difference_gate

end Erdos30.SidonEnergyGate
