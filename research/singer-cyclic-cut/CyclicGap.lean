
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib
import Mathlib.Tactic.Ring

/-!
# Lossless cyclic-cut arithmetic
If k increasing marks occupy [0,M), their k cyclic gaps total M.
Hence some gap exceeds q whenever k*q < M. This is an
unconditional finite lemma; no Sidon hypothesis is silently assumed.
-/
namespace Erdos30.CyclicCut

theorem telescoping_gaps (b : ℕ → ℕ) (k : ℕ)
    (hb : ∀ i < k, b i ≤ b (i + 1)) :
    (∑ i ∈ Finset.range k, (b (i + 1) - b i)) + b 0 = b k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hprev : ∀ i < k, b i ≤ b (i + 1) := by
      intro i hi
      exact hb i (by omega)
    have hsum := ih hprev
    have hlast := hb k (by omega)
    rw [Finset.sum_range_succ]
    omega

theorem long_cyclic_gap (a : ℕ → ℕ) (k M q : ℕ)
    (hk : 0 < k)
    (ha_strict : ∀ i j, i < j → j < k → a i < a j)
    (ha_bound : ∀ i < k, a i < M)
    (hbudget : k * q < M) :
    ∃ i < k,
      q < (if i + 1 < k then a (i + 1) - a i else M + a 0 - a i) := by
  let b : ℕ → ℕ := fun i => if i < k then a i else M + a 0
  have hmono : ∀ i < k, b i ≤ b (i + 1) := by
    intro i hi
    by_cases hnext : i + 1 < k
    · simp only [b, if_pos hi, if_pos hnext]
      exact Nat.le_of_lt (ha_strict i (i + 1) (by omega) hnext)
    · simp only [b, if_pos hi, if_neg hnext]
      have hlt := ha_bound i hi
      omega
  have hsum := telescoping_gaps b k hmono
  have hb0 : b 0 = a 0 := by simp [b, hk]
  have hbk : b k = M + a 0 := by simp [b]
  rw [hb0, hbk] at hsum
  have hsum_eq : (∑ i ∈ Finset.range k, (b (i + 1) - b i)) = M := by omega
  by_contra hnone
  have hsmall : ∀ i < k, b (i + 1) - b i ≤ q := by
    intro i hi
    have hn : ¬ q < (if i + 1 < k then a (i + 1) - a i
                  else M + a 0 - a i) := by
      intro h
      apply hnone
      exact ⟨i, hi, h⟩
    by_cases hnext : i + 1 < k
    · simpa [b, hi, hnext] using (Nat.le_of_not_gt hn)
    · simpa [b, hi, hnext] using (Nat.le_of_not_gt hn)
  have hsum_le : (∑ i ∈ Finset.range k, (b (i + 1) - b i)) ≤ k * q := by
    calc
      _ ≤ ∑ _i ∈ Finset.range k, q :=
        Finset.sum_le_sum (fun i hi => hsmall i (Finset.mem_range.mp hi))
      _ = k * q := by simp
  omega

theorem singer_gap_budget (p : ℕ) :
    (p + 1) * p < p ^ 2 + p + 1 := by
  nlinarith

theorem bose_gap_budget {p : ℕ} (hp : 2 ≤ p) :
    p * (p - 1) < p ^ 2 - 1 := by
  nlinarith [Nat.sub_add_cancel (show 1 ≤ p by omega)]

#print axioms Erdos30.CyclicCut.telescoping_gaps
#print axioms Erdos30.CyclicCut.long_cyclic_gap
#print axioms Erdos30.CyclicCut.singer_gap_budget
#print axioms Erdos30.CyclicCut.bose_gap_budget

end Erdos30.CyclicCut
