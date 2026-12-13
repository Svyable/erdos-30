
/-! The finite collision obstruction used in the cyclic-gap stability proof.
A color is one of four periodic bins. We count unordered equal-color pairs. -/
namespace SidonFourBin

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n+n

def samePairs : List Nat → Nat
  | [] => 0
  | a::xs => xs.count a + samePairs xs

theorem pairs_linear (n : Nat) : 3*n ≤ pairs n+6 := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : n < 3
    · have hh : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hh with hh | hh | hh <;> subst n <;> decide
    · simp only [pairs]
      omega

theorem four_count (xs : List Nat) (h : ∀ c ∈ xs, c < 4) :
    xs.count 0 + xs.count 1 + xs.count 2 + xs.count 3 = xs.length := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> subst a <;>
      simp only [List.count_cons, List.length_cons, Nat.reduceBEq, Bool.false_eq_true,
        ite_false, ite_true, Nat.add_zero] <;> omega

theorem four_pairs (xs : List Nat) (h : ∀ c ∈ xs, c < 4) :
    samePairs xs = pairs (xs.count 0) + pairs (xs.count 1) +
      pairs (xs.count 2) + pairs (xs.count 3) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    have hc : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hc with hc | hc | hc | hc <;> subst a <;>
      simp only [samePairs, List.count_cons, Nat.reduceBEq, Bool.false_eq_true,
        ite_false, ite_true, Nat.add_zero, pairs] <;> omega

theorem sixteen_four_bins (xs : List Nat) (hlen : xs.length = 16)
    (h : ∀ c ∈ xs, c < 4) : 24 ≤ samePairs xs := by
  have h1 := four_count xs h
  have h2 := four_pairs xs h
  have h3 := pairs_linear (xs.count 0)
  have h4 := pairs_linear (xs.count 1)
  have h5 := pairs_linear (xs.count 2)
  have h6 := pairs_linear (xs.count 3)
  omega

theorem sharp_control : samePairs [0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3] = 24 := by decide

/-- Exact rational budget arithmetic. If every one of 120 unordered
pairs agrees in color with probability at most 13/75, the expected
number of agreements is strictly smaller than the universal floor. -/
theorem four_bin_budget_gap : 120*13 < 24*75 := by decide

#print axioms SidonFourBin.pairs_linear
#print axioms SidonFourBin.four_count
#print axioms SidonFourBin.four_pairs
#print axioms SidonFourBin.sixteen_four_bins
#print axioms SidonFourBin.sharp_control
#print axioms SidonFourBin.four_bin_budget_gap
end SidonFourBin
