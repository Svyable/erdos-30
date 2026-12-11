/-
  Erdős Problem #30 — Singer's lower bound (`erdos_30.variants.singer`):
  assembly of the Bose–Chowla/Singer Sidon construction (`SingerCore.lean`,
  size `p` in `[1, p² - 1]` for prime `p`) with prime gaps `o(x)`
  (`prime_gap_o` in `PrimeGap.lean`, from the vendored medium-strength PNT
  in `PrimeNumberTheoremAnd/` + `MediumTheta.lean`).

  Statement pinned byte-exactly to `FormalConjectures/ErdosProblems/30.lean`
  (google-deepmind/formal-conjectures, main, fetched 2026-12-10), with
  `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)` from `Erdos30.lean`.

  For `δ = min ε (1/2)` and all large `N` there is a prime `p` with
  `(1 - δ)√(N+1) < p ≤ √(N+1)`. Then `p² - 1 ≤ N`, so the Sidon set of
  size `p` lies in `[1, N]`, giving `(1 - ε)√N ≤ (1 - δ)√(N+1) < p ≤ h N`.

  Classical result (Singer 1938), formalized; not new mathematics.
  Toolchain: leanprover/lean4:v4.35.0-rc2, Mathlib v4.35.0-rc2.
-/
import SingerCore
import PrimeGap
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter

namespace Erdos30

/--
Singer's construction [Si38] shows $h(N) \ge (1 - o(1)) N^{1/2}$ for all $N$.
-/
theorem erdos_30.variants.singer :
    ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ h N := by
  intro ε hε
  set δ : ℝ := min ε (1 / 2) with hδdef
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ < 1 := lt_of_le_of_lt (min_le_right ε (1 / 2)) (by norm_num)
  have hδε : δ ≤ ε := min_le_left ε (1 / 2)
  -- Prime gaps are `o(x)`, applied at `x = √(N+1) → ∞`.
  have htendsto : Tendsto (fun N : ℕ => Real.sqrt ((N : ℝ) + 1)) atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hev := htendsto.eventually (prime_gap_o δ hδ0)
  filter_upwards [hev] with N hN
  obtain ⟨p, hp, hp_lower, hp_upper⟩ := hN
  obtain ⟨B, hB_sub, hB_card, hB_sidon⟩ := exists_sidon_card_prime hp
  -- `p ≤ √(N+1)`, so `p ^ 2 - 1 ≤ N` and `B ⊆ [1, N]`.
  have hp_sq : p ^ 2 ≤ N + 1 := by
    have h1 : (p : ℝ) ^ 2 ≤ (N : ℝ) + 1 := by
      have h2 : (p : ℝ) ^ 2 ≤ (Real.sqrt ((N : ℝ) + 1)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hp_upper 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have h3 : ((p ^ 2 : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast h3
  have hB_sub_N : B ⊆ Finset.Icc 1 N :=
    hB_sub.trans (Finset.Icc_subset_Icc_right (by omega))
  have hp_le_h : p ≤ h N :=
    (Finset.le_maxSidonSubsetCard_iff p hp.pos (Finset.Icc 1 N)).mpr
      ⟨B, hB_sub_N, hB_card, hB_sidon⟩
  -- `(1 - ε)√N ≤ (1 - δ)√(N+1) < p ≤ h N`.
  have hsqrt_le : (N : ℝ).sqrt ≤ Real.sqrt ((N : ℝ) + 1) :=
    Real.sqrt_le_sqrt (by linarith)
  have h1 : (1 - ε) * (N : ℝ).sqrt ≤ (1 - δ) * Real.sqrt ((N : ℝ) + 1) := by
    apply mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _)
    linarith
  have h2 : (p : ℝ) ≤ (h N : ℝ) := by exact_mod_cast hp_le_h
  linarith

#print axioms Erdos30.erdos_30.variants.singer

end Erdos30
