/-
  Leapfrog² lower-bound claim: the largest Sidon set beats `√N` for
  infinitely many `N`.

  Two constructions, kept separate because their margins differ:

  1. **Bose–Chowla (proved here, unconditional).**  For every prime `p`
     there is a Sidon set of size `p` in `{1, …, p² - 1}`
     (`Erdos30.exists_sidon_card_prime`, `SingerCore.lean` in
     `Svyable/erdos-30`).  Hence `h (p² - 1) ≥ p > √(p² - 1)`, so
     `√N < h N` for infinitely many `N` (take `N = p² - 1`, `p` prime).
     The margin `p - √(p² - 1) = 1 / (p + √(p² - 1))` tends to `0`:
     this proves strict beating infinitely often, **not**
     `h N ≥ √N + c` for any fixed `c > 0`, and not `√N + ω(1)`.

  2. **Singer perfect difference set (interface only).**  Singer's
     construction gives a Sidon set of size `p + 1` modulo
     `p² + p + 1`, hence in `{1, …, p² + p + 1}` after choosing
     representatives, with margin
     `(p + 1) - √(p² + p + 1) = p / (p + 1 + √(p² + p + 1)) > 1/3`
     for `p ≥ 2`, tending to `1/2`.  We do **not** import that
     construction here: the published Lean formalization
     (Hulak–Ramos–de Queiroz, arXiv:2605.03274) is public at
     https://github.com/d0d1/singer-theorem-lean (pinned
     4a19ca6167dd160b6d16f762c586cfd22d631c69, GPL-3.0-only).
     We do not copy GPL source into this repo. Independently,
     laughingbear's `erdos-30-lean` (Apache-2.0) proves the
     Bose–Chowla form, not the `p + 1` form.  So the Singer margin
     is stated as a conditional implication with the construction
     as an explicit hypothesis — clone inherits the plan, never
     the status.

  Classical mathematics (Singer 1938, Bose–Chowla 1962); the
  infinitely-often strict inequality is a formalized corollary,
  not a new theorem and not an Erdős #30 resolution.  In
  particular `C* = limsup (h N - √N) / N^(1/4) ≥ 0` is all this
  gives on the Leapfrog² scale; no positive `C*` is claimed.

  Toolchain: leanprover/lean4:v4.35.0-rc2 (the `Svyable/erdos-30`
  pin), Mathlib v4.35.0-rc2.  Build:
  `lake env lean -DwarningAsError=true Leapfrog2.lean` inside that
  repo (it imports `SingerCore`).
-/
import SingerCore
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Filter

namespace Erdos30

/-- Bose–Chowla beats the square root at `N = p² - 1` for every prime `p`:
`√(p² - 1) < p ≤ h (p² - 1)`. -/
theorem sqrt_lt_h_prime_sq_sub_one {p : ℕ} (hp : p.Prime) :
    Real.sqrt (p ^ 2 - 1 : ℕ) < h (p ^ 2 - 1) := by
  obtain ⟨B, hB_sub, hB_card, hB_sidon⟩ := exists_sidon_card_prime hp
  have hp_le_h : p ≤ h (p ^ 2 - 1) :=
    (Finset.le_maxSidonSubsetCard_iff p hp.pos (Finset.Icc 1 (p ^ 2 - 1))).mpr
      ⟨B, hB_sub, hB_card, hB_sidon⟩
  have hsqrt_lt : Real.sqrt ((p ^ 2 - 1 : ℕ) : ℝ) < p := by
    rw [Real.sqrt_lt' (by exact_mod_cast hp.pos)]
    have hp2 : 2 ≤ p := hp.two_le
    have hcast : (((p ^ 2 - 1 : ℕ)) : ℝ) = (p : ℝ) ^ 2 - 1 := by
      rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2)]
      push_cast
      ring
    rw [hcast]
    nlinarith
  exact hsqrt_lt.trans_le (by exact_mod_cast hp_le_h)

/-- **Leapfrog² claim, proved form:** the largest Sidon set in
`{1, …, N}` beats `√N` for infinitely many `N`. -/
theorem frequently_sqrt_lt_h :
    ∃ᶠ N : ℕ in atTop, Real.sqrt N < h N := by
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (a + 2)
  refine ⟨p ^ 2 - 1, ?_, sqrt_lt_h_prime_sq_sub_one hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  have hpp : 2 * p ≤ p ^ 2 := by
    rw [pow_two]; exact Nat.mul_le_mul_right p hp2
  omega

/-- The Bose–Chowla margin is positive but vanishing: at `N = p² - 1`
the excess over `√N` certified here is at most `1 / p`.  (So this
route alone cannot give `h N ≥ √N + c` infinitely often.) -/
theorem bose_margin_le {p : ℕ} (hp : p.Prime) :
    (p : ℝ) - Real.sqrt ((p ^ 2 - 1 : ℕ) : ℝ) ≤ 1 / p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcast : (((p ^ 2 - 1 : ℕ)) : ℝ) = (p : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p ^ 2)]
    push_cast
    ring
  set s : ℝ := Real.sqrt ((p ^ 2 - 1 : ℕ) : ℝ) with hsdef
  have hp2R : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hs_sq : s ^ 2 = (p : ℝ) ^ 2 - 1 := by
    rw [hsdef, hcast, Real.sq_sqrt (by nlinarith [hp_pos, hp2R])]
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hprod : ((p : ℝ) - s) * ((p : ℝ) + s) = 1 := by
    nlinarith [hs_sq]
  have hmargin : (p : ℝ) - s = 1 / ((p : ℝ) + s) := by
    rw [eq_div_iff (ne_of_gt (by positivity : (0 : ℝ) < p + s))]
    linarith [hprod]
  rw [hmargin]
  exact one_div_le_one_div_of_le hp_pos (by linarith)

/-- **Singer interface (conditional).**  *If* a Sidon set of size
`p + 1` exists in `{1, …, p² + p + 1}` (Singer's perfect difference
set, representatives chosen in the interval), *then* the margin
over `√N` at `N = p² + p + 1` exceeds `1/3`.  The hypothesis is
not discharged in this file; see the header for the license /
provenance reason. -/
theorem singer_margin_of_exists {p : ℕ} (hp : 2 ≤ p)
    (hex : ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (p ^ 2 + p + 1) ∧
      B.card = p + 1 ∧ IsSidon (B : Set ℕ)) :
    Real.sqrt ((p ^ 2 + p + 1 : ℕ) : ℝ) + 1 / 3 < h (p ^ 2 + p + 1) := by
  obtain ⟨B, hB_sub, hB_card, hB_sidon⟩ := hex
  have hle : p + 1 ≤ h (p ^ 2 + p + 1) :=
    (Finset.le_maxSidonSubsetCard_iff (p + 1) (by omega)
      (Finset.Icc 1 (p ^ 2 + p + 1))).mpr ⟨B, hB_sub, hB_card, hB_sidon⟩
  have hsqrt_lt : Real.sqrt ((p ^ 2 + p + 1 : ℕ) : ℝ) + 1 / 3 < p + 1 := by
    have hcast : (((p ^ 2 + p + 1 : ℕ)) : ℝ) = (p : ℝ) ^ 2 + p + 1 := by
      push_cast
      ring
    rw [hcast]
    have h1 : Real.sqrt ((p : ℝ) ^ 2 + p + 1) < (p : ℝ) + 2 / 3 := by
      rw [Real.sqrt_lt' (by positivity)]
      nlinarith [(show (2 : ℝ) ≤ p by exact_mod_cast hp)]
    linarith
  exact hsqrt_lt.trans_le (by exact_mod_cast hle)

#print axioms Erdos30.sqrt_lt_h_prime_sq_sub_one
#print axioms Erdos30.frequently_sqrt_lt_h
#print axioms Erdos30.bose_margin_le
#print axioms Erdos30.singer_margin_of_exists

end Erdos30
