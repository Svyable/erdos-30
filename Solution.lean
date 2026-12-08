/-
  Erdős 30 — Solution: the Erdős–Turán asymptotic upper bound.

  Each declaration below has the same name and statement as its counterpart
  in `Challenge.lean` (Palomar convention). The definitions `IsSidon`,
  `Finset.maxSidonSubsetCard`, and `Erdos30.h` come from `Erdos30.lean`,
  where `Erdos30.lindstrom` is proved sorry-free (Lindström 1969).

  The headline theorem `erdos_turan` is the `∃ C` asymptotic variant of the
  Lindström bound: for `N ≥ 1`, `1 ≤ N^(1/4)`, so
  `h N ≤ √N + N^(1/4) + 1 ≤ √N + 2 * N^(1/4)`. Take `C = 2`.
-/
module

public import Erdos30

@[expose] public section

open Filter

namespace Erdos30

/-- Erdős and Turán [ErTu41] proved `h(N) ≤ √N + O(N^{1/4})`. -/
theorem erdos_turan :
    ∃ C : ℝ, ∀ᶠ N in atTop, (h N : ℝ) ≤ (N : ℝ).sqrt + C * (N : ℝ) ^ (4⁻¹ : ℝ) := by
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩⟩
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ (4⁻¹ : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
  have hl := lindstrom N
  linarith

#print axioms Erdos30.erdos_turan

end Erdos30
