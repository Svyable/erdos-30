/-
Erdős #30 — S11 kernel comparability, finite/scalar core (research).

Boxcar lag weight at window `H`, lag `d < H`:
  `C_box(d) = (H - d) / H^2 = (1/H)(1 - d/H)`.
General kernel: a probability vector `p` on the window (discrete
density `H * p i`), lag weight = autocorrelation
  `C_p(d) = ∑_{i < H - d} p i * p (i + d)`.
Missing-difference mass `d_N` is (up to the common `N^{1/4}` scale) a
sum of lag weights over missing lags, so pointwise lag-weight
comparability transfers ML-type lower bounds between kernels.

Proved here (Lean, finite):
  1. Upper comparability is FREE under bounded density:
     `p i ≤ M / H` for all `i` ⟹ `C_p(d) ≤ M^2 * C_box(d)`.
     Hence `d_K ≤ M^2 * d_box`, so ML_K̄ ⟹ boxcar ML
     (with `δ ↦ δ / M^2`) — the direction Theorem C* consumes —
     for every fixed parent kernel `K̄` (finite blocks ⟹ bounded
     density, with parent-dependent `M`).
  2. Lower comparability holds under density bounded below:
     `m / H ≤ p i` for all `i` ⟹ `m^2 * C_box(d) ≤ C_p(d)`.
     Hence `m^2 * d_box ≤ d_K`, so boxcar ML ⟹ ML_K̄
     (with `δ ↦ m^2 * δ`) IF the parent kernel density is bounded
     below on its whole window.
  3. Lower comparability is FALSE for general kernels: the symmetric
     probability kernel `p = (1/2, 0, 0, 1/2)` on `H = 4` has
     `C_p(1) = 0 < C_box(1)`.  No `c₁ > 0` works for all kernels.
  4. Upper comparability with a kernel-independent constant is also
     false without the density bound: endpoint kernels
     `p = (1/2, 0, …, 0, 1/2)` have `C_p(H-1) = 1/4` while
     `C_box(H-1) = 1 / H^2`, ratio `H^2 / 4 → ∞`.

So S11 is not a free bridge in either direction as stated for
"every fixed parent kernel" without hypotheses: the load-bearing
hypotheses are exactly (a) bounded density (automatic for a fixed
finite-block parent, constant depends on the parent) for
ML_K̄ ⟹ boxcar ML, and (b) a positive lower density /
lag-positivity check on the specific parent for the reverse
boxcar ML ⟹ ML_K̄.  See
`KERNEL-COMPARABILITY.md` for the asymptotic statement, the
support-scale (`α ≠ 1`) residual, and hypotheses crossed vs residual.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Archimedean.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic

open Finset Filter

namespace KernelComparability

/-- Boxcar lag weight: `(H - d) / H^2` for `d < H`, else `0`. -/
noncomputable def boxWeight (H d : ℕ) : ℝ :=
  if d < H then (H - d : ℝ) / H ^ 2 else 0

/-- Autocorrelation lag weight of a kernel `p` on a window of size `H`. -/
noncomputable def lagWeight (p : ℕ → ℝ) (H d : ℕ) : ℝ :=
  ∑ i ∈ range (H - d), p i * p (i + d)

/-- Missing-difference mass over a finite set of missing lags. -/
noncomputable def missingMass (w : ℕ → ℝ) (missing : Finset ℕ) : ℝ :=
  ∑ d ∈ missing, w d

theorem boxWeight_of_lt {H d : ℕ} (h : d < H) :
    boxWeight H d = (H - d : ℝ) / H ^ 2 := by simp [boxWeight, h]

theorem boxWeight_pos {H d : ℕ} (h : d < H) : 0 < boxWeight H d := by
  rw [boxWeight_of_lt h]
  have hH : (0 : ℝ) < H := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le d) h
  have hd : (0 : ℝ) < H - d := by
    have : d < H := h
    have h1 : (d : ℝ) < H := by exact_mod_cast this
    linarith
  positivity

/-- **Upper comparability from bounded density.**  If `p i ≤ M / H`
on the window and `p ≥ 0`, then `C_p(d) ≤ M^2 * C_box(d)`. -/
theorem lagWeight_le_of_density_le {p : ℕ → ℝ} {H d : ℕ} {M : ℝ}
    (hH : 0 < H) (hd : d < H)
    (hp0 : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ M / H) (_hM : 0 ≤ M) :
    lagWeight p H d ≤ M ^ 2 * boxWeight H d := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hterm : ∀ i ∈ range (H - d), p i * p (i + d) ≤ (M / H) ^ 2 := by
    intro i _
    have h1 : p i * p (i + d) ≤ (M / H) * (M / H) :=
      mul_le_mul (hpM i) (hpM (i + d)) (hp0 (i + d))
        (le_trans (hp0 i) (hpM i))
    calc p i * p (i + d) ≤ (M / H) * (M / H) := h1
      _ = (M / H) ^ 2 := by ring
  calc lagWeight p H d
      ≤ ∑ _i ∈ range (H - d), (M / H) ^ 2 := sum_le_sum hterm
    _ = (H - d : ℝ) * (M / H) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hd.le]
    _ = M ^ 2 * boxWeight H d := by
        rw [boxWeight_of_lt hd]
        field_simp

/-- **Lower comparability from density bounded below.**  If
`m / H ≤ p i` on the window, then `m^2 * C_box(d) ≤ C_p(d)`. -/
theorem lagWeight_ge_of_density_ge {p : ℕ → ℝ} {H d : ℕ} {m : ℝ}
    (hH : 0 < H) (hd : d < H)
    (hpm : ∀ i, m / H ≤ p i) (hm : 0 ≤ m) :
    m ^ 2 * boxWeight H d ≤ lagWeight p H d := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hmH : (0 : ℝ) ≤ m / H := by positivity
  have hterm : ∀ i ∈ range (H - d), (m / H) ^ 2 ≤ p i * p (i + d) := by
    intro i _
    have h1 : (m / H) * (m / H) ≤ p i * p (i + d) :=
      mul_le_mul (hpm i) (hpm (i + d)) hmH (le_trans hmH (hpm i))
    calc (m / H) ^ 2 = (m / H) * (m / H) := by ring
      _ ≤ p i * p (i + d) := h1
  calc m ^ 2 * boxWeight H d
      = (H - d : ℝ) * (m / H) ^ 2 := by
        rw [boxWeight_of_lt hd]
        field_simp
    _ = ∑ _i ∈ range (H - d), (m / H) ^ 2 := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_sub hd.le]
    _ ≤ lagWeight p H d := sum_le_sum hterm

/-- Missing-mass transfer, upper direction: bounded density gives
`mass_K ≤ M^2 * mass_box` over any finite missing-lag set inside the
window.  Contrapositively a boxcar ML lower bound `δ ≤ mass_box`
implies `δ / M^2 ≤ mass_K` is NOT what this gives — read carefully:
this bounds `mass_K` above by boxcar mass, so a lower bound on
`mass_K` (ML_K̄) implies a lower bound on `mass_box`.  The reverse
transfer uses `missingMass_ge_of_density_ge`.  Both are stated so the
direction bookkeeping is machine-checked, not asserted. -/
theorem missingMass_le_of_density_le {p : ℕ → ℝ} {H : ℕ} {M : ℝ}
    (hH : 0 < H) (hp0 : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ M / H)
    (hM : 0 ≤ M) {missing : Finset ℕ} (hmiss : ∀ d ∈ missing, d < H) :
    missingMass (lagWeight p H) missing
      ≤ M ^ 2 * missingMass (boxWeight H) missing := by
  unfold missingMass
  rw [Finset.mul_sum]
  exact sum_le_sum fun d hd =>
    lagWeight_le_of_density_le hH (hmiss d hd) hp0 hpM hM

/-- Missing-mass transfer, lower direction: density bounded below
gives `m^2 * mass_box ≤ mass_K`, so a boxcar ML lower bound implies
an ML_K̄ lower bound.  Without a lower-density hypothesis this
direction fails in general (see counterexample below). -/
theorem missingMass_ge_of_density_ge {p : ℕ → ℝ} {H : ℕ} {m : ℝ}
    (hH : 0 < H) (hpm : ∀ i, m / H ≤ p i) (hm : 0 ≤ m)
    {missing : Finset ℕ} (hmiss : ∀ d ∈ missing, d < H) :
    m ^ 2 * missingMass (boxWeight H) missing
      ≤ missingMass (lagWeight p H) missing := by
  unfold missingMass
  rw [Finset.mul_sum]
  exact sum_le_sum fun d hd =>
    lagWeight_ge_of_density_ge hH (hmiss d hd) hpm hm

/-- Scalar ML transfer: a pointwise comparison `x ≤ C * y` with
`C > 0` turns an eventual lower bound on `x` into one on `y`, with
`δ ↦ δ / C`.  (The `liminf` form follows from the same pointwise
inequality; see the accompanying note.) -/
theorem eventually_ge_of_le_mul {x y : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C)
    (hxy : ∀ N, x N ≤ C * y N)
    (hx : ∀ᶠ N in Filter.atTop, δ ≤ x N) :
    ∀ᶠ N in Filter.atTop, δ / C ≤ y N := by
  filter_upwards [hx] with N hN
  rw [div_le_iff₀ hC]
  calc δ ≤ x N := hN
    _ ≤ C * y N := hxy N
    _ = y N * C := mul_comm _ _

/-- **Counterexample to unconditional lower comparability.**
The symmetric probability kernel `(1/2, 0, 0, 1/2)` on `H = 4` has
zero lag-1 weight while the boxcar weight is positive.  Hence no
`c₁ > 0` satisfies `c₁ * C_box(d) ≤ C_p(d)` for all kernels `p`,
even symmetric probability kernels. -/
theorem not_lower_comparable_all_kernels :
    ¬ ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ (p : ℕ → ℝ) (H d : ℕ),
        d < H → c₁ * boxWeight H d ≤ lagWeight p H d := by
  rintro ⟨c₁, hc₁, h⟩
  let p : ℕ → ℝ := fun i => if i = 0 ∨ i = 3 then 1 / 2 else 0
  have hlag : lagWeight p 4 1 = 0 := by
    unfold lagWeight p
    norm_num [Finset.sum_range_succ]
  have hbox : 0 < boxWeight 4 1 := boxWeight_pos (by norm_num)
  have := h p 4 1 (by norm_num)
  rw [hlag] at this
  have : 0 < c₁ * boxWeight 4 1 := mul_pos hc₁ hbox
  linarith

/-- **Counterexample to kernel-independent upper comparability.**
Endpoint kernels `(1/2, 0, …, 0, 1/2)` have lag-`(H-1)` weight
`1/4` against boxcar weight `1 / H^2`; the ratio is unbounded in
`H`.  The density bound in `lagWeight_le_of_density_le` (with
parent-dependent `M`) is therefore necessary, not cosmetic. -/
theorem not_upper_comparable_uniform :
    ¬ ∃ c₂ : ℝ, ∀ (p : ℕ → ℝ) (H d : ℕ),
        d < H → lagWeight p H d ≤ c₂ * boxWeight H d := by
  rintro ⟨c₂, h⟩
  -- Choose `H` with `H^2 > 4 * max c₂ 0 + 4`, so `1/4 > c₂ / H^2`.
  obtain ⟨H, hH⟩ := exists_nat_gt (4 * max c₂ 0 + 4)
  have hH2 : 2 ≤ H := by
    by_contra hlt
    have hlt' : H < 2 := by omega
    interval_cases H <;> norm_num at hH <;> linarith [le_max_right c₂ 0]
  let p : ℕ → ℝ := fun i => if i = 0 ∨ i = H - 1 then 1 / 2 else 0
  have hd : H - 1 < H := by omega
  have hlag : lagWeight p H (H - 1) = 1 / 4 := by
    unfold lagWeight p
    have : H - (H - 1) = 1 := by omega
    rw [this]
    have hne : H - 1 ≠ 0 := by omega
    simp only [Finset.sum_range_one, zero_add]
    norm_num [hne]
  have hbox : boxWeight H (H - 1) = 1 / H ^ 2 := by
    rw [boxWeight_of_lt hd, Nat.cast_sub (by omega : 1 ≤ H)]
    push_cast
    have h1 : (H : ℝ) - (H - 1) = 1 := by ring
    rw [h1]
  have hle := h p H (H - 1) hd
  rw [hlag, hbox] at hle
  have hH' : (0 : ℝ) < H := by exact_mod_cast (by omega : 0 < H)
  have hsq : (4 * max c₂ 0 + 4 : ℝ) < H := hH
  have hc2 : c₂ ≤ max c₂ 0 := le_max_left _ _
  have hHge : (2 : ℝ) ≤ H := by exact_mod_cast hH2
  have hkey : c₂ / H ^ 2 < 1 / 4 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < H ^ 2)]
    nlinarith [sq_nonneg ((H : ℝ) - 2), hsq, hc2, hHge,
      le_max_right c₂ (0 : ℝ)]
  rw [mul_one_div] at hle
  linarith

#print axioms lagWeight_le_of_density_le
#print axioms lagWeight_ge_of_density_ge
#print axioms missingMass_le_of_density_le
#print axioms missingMass_ge_of_density_ge
#print axioms eventually_ge_of_le_mul
#print axioms not_lower_comparable_all_kernels
#print axioms not_upper_comparable_uniform

end KernelComparability
