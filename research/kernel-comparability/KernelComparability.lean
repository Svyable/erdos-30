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
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat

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

/-! ## Support-scale `α ≠ 1`: edge/tail mass is necessary and sufficient

The comparability above pins kernel and boxcar to the same window.
The parent's window is `H ≍ √(a/b) N^{3/4}`, i.e. `αH` against
boxcar `H = ⌊N^{3/4}⌋` with `α = √(a/b)` not pinned to `1`.
Below: (i) unconditional transfer at `α = 2` is false even for
bounded-density (uniform) kernels and missing lags strictly inside
the boxcar window — the edge band near `d = H` is where mass hides,
ratio `(H+1)/4 → ∞`; (ii) lags in the tail `[H, αH)` are invisible
to boxcar; (iii) with the edge+tail mass kept explicit, transfer
holds with constant `H/(H-T)` on lags below any threshold `T < H`.
So `α = 1` cannot be pinned for free, and the exact residual is
edge+tail missing mass `= o(1)` at the `N^{1/4}` scale.  No `δ`
is produced here. -/

/-- On lags bounded away from the edge (`d < T < H ≤ H'`), the
larger-window boxcar weight is controlled by the `H`-boxcar weight
with constant `H/(H-T)`. -/
theorem boxWeight_le_of_lt_threshold {H H' T d : ℕ}
    (hT : T < H) (hd : d < T) (hHH' : H ≤ H') :
    boxWeight H' d ≤ (H / (H - T : ℝ)) * boxWeight H d := by
  have hH : (0 : ℝ) < H := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le T) hT
  have hH' : (0 : ℝ) < H' := by
    exact_mod_cast lt_of_lt_of_le (lt_of_le_of_lt (Nat.zero_le T) hT) hHH'
  have hdH : d < H := lt_trans hd hT
  have hdH' : d < H' := lt_of_lt_of_le hdH hHH'
  have hHT : (0 : ℝ) < H - T := by
    have : (T : ℝ) < H := by exact_mod_cast hT
    linarith
  have h1 : boxWeight H' d ≤ 1 / H := by
    rw [boxWeight_of_lt hdH']
    have hle : ((H' : ℝ) - d) / H' ^ 2 ≤ 1 / H' := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < H' ^ 2)]
      have hd' : (0 : ℝ) ≤ d := by positivity
      have he : (1 / (H' : ℝ)) * (H' : ℝ) ^ 2 = (H' : ℝ) := by field_simp
      rw [he]
      linarith
    refine le_trans hle ?_
    apply one_div_le_one_div_of_le hH
    exact_mod_cast hHH'
  have h2 : (1 : ℝ) / H ≤ (H / (H - T : ℝ)) * boxWeight H d := by
    rw [boxWeight_of_lt hdH]
    have hge : ((H : ℝ) - T) ≤ H - d := by
      have h1' : (d : ℝ) ≤ T := by exact_mod_cast hd.le
      linarith
    have heq : (H / (H - T : ℝ)) * (((H : ℝ) - d) / H ^ 2)
        = ((H : ℝ) - d) / ((H - T) * H) := by
      field_simp
    rw [heq, div_le_iff₀ hH]
    have he2 : ((H : ℝ) - d) / ((H - T) * H) * H = ((H : ℝ) - d) / (H - T) := by
      field_simp
    rw [he2, le_div_iff₀ hHT]
    nlinarith [hge, hHT]
  exact le_trans h1 h2

/-- **α-transfer with explicit edge+tail residual.**  Kernel on the
larger window `H' ≥ H` with density `≤ M/H'`: its missing mass is
controlled by the `H`-boxcar mass below threshold `T`, plus the
`H'`-boxcar mass of the edge+tail lags `≥ T`, kept explicit.
Transfer of an ML lower bound therefore needs exactly that
edge+tail term to be `o(1)` at scale; it cannot be dropped
(next theorems). -/
theorem missingMass_alpha_split {p : ℕ → ℝ} {H H' T : ℕ} {M : ℝ}
    (hH : 0 < H) (hT : T < H) (hHH' : H ≤ H')
    (hp0 : ∀ i, 0 ≤ p i) (hpM : ∀ i, p i ≤ M / H') (hM : 0 ≤ M)
    {missing : Finset ℕ} (hmiss : ∀ d ∈ missing, d < H') :
    missingMass (lagWeight p H') missing
      ≤ M ^ 2 * ((H / (H - T : ℝ))
          * missingMass (boxWeight H) (missing.filter (· < T))
        + missingMass (boxWeight H') (missing.filter (fun d => ¬ d < T))) := by
  have hH' : 0 < H' := lt_of_lt_of_le hH hHH'
  have hmain := missingMass_le_of_density_le hH' hp0 hpM hM hmiss
  have hsplit : missingMass (boxWeight H') missing
      = missingMass (boxWeight H') (missing.filter (· < T))
        + missingMass (boxWeight H') (missing.filter (fun d => ¬ d < T)) := by
    unfold missingMass
    rw [← Finset.sum_filter_add_sum_filter_not missing (· < T) (boxWeight H')]
  have hfilter : missingMass (boxWeight H') (missing.filter (· < T))
      ≤ (H / (H - T : ℝ)) * missingMass (boxWeight H) (missing.filter (· < T)) := by
    unfold missingMass
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    rw [Finset.mem_filter] at hd
    exact boxWeight_le_of_lt_threshold hT hd.2 hHH'
  have hM2 : (0 : ℝ) ≤ M ^ 2 := by positivity
  calc missingMass (lagWeight p H') missing
      ≤ M ^ 2 * missingMass (boxWeight H') missing := hmain
    _ = M ^ 2 * (missingMass (boxWeight H') (missing.filter (· < T))
          + missingMass (boxWeight H') (missing.filter (fun d => ¬ d < T))) := by
        rw [hsplit]
    _ ≤ M ^ 2 * ((H / (H - T : ℝ))
          * missingMass (boxWeight H) (missing.filter (· < T))
        + missingMass (boxWeight H') (missing.filter (fun d => ¬ d < T))) := by
        apply mul_le_mul_of_nonneg_left _ hM2
        linarith [hfilter]

/-- Uniform-density kernel on window `2H` (density `1`, i.e.
`p i = 1/(2H)`): lag weight at the edge lag `H - 1` is
`(H+1)/(4H²)` against boxcar `1/H²`. -/
theorem uniform_lagWeight_edge {H : ℕ} (hH : 0 < H) :
    lagWeight (fun _ => 1 / (2 * H : ℝ)) (2 * H) (H - 1)
      = (H + 1) / (4 * H ^ 2) := by
  unfold lagWeight
  have hrange : 2 * H - (H - 1) = H + 1 := by omega
  rw [hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hH' : (H : ℝ) ≠ 0 := by exact_mod_cast hH.ne'
  field_simp
  push_cast
  ring

/-- **Edge obstruction at `α = 2`.**  No constant `C` gives
`C_{K,2H}(d) ≤ C · C_box,H(d)` for all bounded-density kernels and
lags `d < H`: the uniform kernel at edge lag `H - 1` has ratio
`(H+1)/4 → ∞`.  Hence ML transfer across `α ≠ 1` without an
edge-mass hypothesis is false, even restricting to missing lags
inside the boxcar window. -/
theorem not_alpha_edge_comparable :
    ¬ ∃ C : ℝ, ∀ (H : ℕ) (p : ℕ → ℝ), 0 < H →
        (∀ i, 0 ≤ p i) → (∀ i, p i ≤ 1 / (2 * H : ℝ)) →
        lagWeight p (2 * H) (H - 1) ≤ C * boxWeight H (H - 1) := by
  rintro ⟨C, hC⟩
  obtain ⟨H, hH⟩ := exists_nat_gt (4 * max C 0 + 4)
  have hHpos : 0 < H := by
    by_contra h
    interval_cases H
    simp at hH
    linarith [le_max_right C 0]
  have h := hC H (fun _ => 1 / (2 * H : ℝ)) hHpos
    (fun _ => by positivity) (fun _ => le_rfl)
  rw [uniform_lagWeight_edge hHpos] at h
  have hbox : boxWeight H (H - 1) = 1 / H ^ 2 := by
    rw [boxWeight_of_lt (by omega : H - 1 < H), Nat.cast_sub (by omega : 1 ≤ H)]
    push_cast
    have h1 : (H : ℝ) - (H - 1) = 1 := by ring
    rw [h1]
  rw [hbox] at h
  have hH' : (0 : ℝ) < H := by exact_mod_cast hHpos
  have hkey : ((H : ℝ) + 1) / 4 ≤ C := by
    have h2 := mul_le_mul_of_nonneg_left h (le_of_lt (by positivity : (0:ℝ) < H ^ 2))
    rw [mul_div_assoc'] at h2
    field_simp at h2
    nlinarith [h2]
  have : (4 * max C 0 + 4 : ℝ) < H := hH
  have hc : C ≤ max C 0 := le_max_left _ _
  linarith

/-- **Tail obstruction at `α = 2`.**  Lag `H` contributes positively
to the `2H`-window kernel but is invisible to `H`-boxcar
(`boxWeight H H = 0`): no constant repairs the tail. -/
theorem alpha_tail_not_comparable {C : ℝ} {H : ℕ} (hH : 0 < H) :
    ¬ lagWeight (fun _ => 1 / (2 * H : ℝ)) (2 * H) H
        ≤ C * boxWeight H H := by
  have hbox : boxWeight H H = 0 := by simp [boxWeight]
  rw [hbox, mul_zero]
  unfold lagWeight
  have hrange : 2 * H - H = H := by omega
  rw [hrange, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  intro hle
  have hpos : (0 : ℝ) < H * (1 / (2 * H) * (1 / (2 * H))) := by positivity
  linarith

#print axioms boxWeight_le_of_lt_threshold
#print axioms missingMass_alpha_split
#print axioms uniform_lagWeight_edge
#print axioms not_alpha_edge_comparable
#print axioms alpha_tail_not_comparable


/-! ## 7. HIDE split: edge mass is quadratically priced, tail mass is not

The `α`-transfer residual of §6 was an edge+tail missing-mass estimate.
The two halves are not symmetric:

* **Edge** (missing lags `d < H`, however close to `H`): a missing set
  of size `L` inside the boxcar window pays boxcar mass at least
  `L(L-1)/(2H²)` (`edge_boxMass_lower`), because the edge distances
  `H - d` are `L` distinct positive integers.  Hence any kernel weight
  bounded by `C/H` on the edge has edge mass `μ` with
  `μ² ≤ 4C² · (boxcar edge mass)` (`edge_mass_sq_le`): edge mass
  cannot hide a fixed `δ` from boxcar — it contributes at least
  quadratically.  The exponent is sharp (missing lags
  `H-L, …, H-1` pay `≈ L²/(2H²)` boxcar against `≈ L/H` kernel mass).
* **Tail** (missing lags `d ≥ H`): boxcar mass is exactly `0` while
  kernel mass `L/(2H)` is available (`tail_hide_mass`).  This is the
  only true HIDE residual: pricing it needs present-density /
  strict-budget input at a larger scale, not lag-weight comparison. -/

/-- Triangular lower bound: `L` distinct naturals sum to at least
`L(L-1)/2`.  (Remove the maximum, which is at least `L-1`, induct.) -/
theorem card_mul_card_sub_one_le_two_sum (s : Finset ℕ) :
    (s.card : ℤ) * (s.card - 1) ≤ 2 * ∑ x ∈ s, (x : ℤ) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | _ n ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp at hn; rw [← hn]; simp
  · obtain ⟨M, hM, hMmax⟩ := Finset.exists_max_image s id hs
    have hcard : (s.erase M).card = s.card - 1 :=
      Finset.card_erase_of_mem hM
    have hlt : (s.erase M).card < n := by
      rw [hcard, ← hn]
      have : 0 < s.card := Finset.card_pos.mpr hs
      omega
    have ih' := ih (s.erase M).card hlt (s.erase M) rfl
    rw [hcard] at ih'
    have hsum : ∑ x ∈ s, (x : ℤ) = ∑ x ∈ s.erase M, (x : ℤ) + M := by
      rw [← Finset.sum_erase_add _ _ hM]
    have hMge : s.card ≤ M + 1 := by
      have hsub : s ⊆ Finset.Iic M := by
        intro x hx
        exact Finset.mem_Iic.mpr (hMmax x hx)
      have h := Finset.card_le_card hsub
      rwa [Nat.card_Iic] at h
    have hcardpos : (1 : ℤ) ≤ s.card := by
      have : 0 < s.card := Finset.card_pos.mpr hs
      exact_mod_cast this
    have hMge' : (s.card : ℤ) - 1 ≤ M := by
      have h : (s.card : ℤ) ≤ M + 1 := by exact_mod_cast hMge
      linarith
    have ih'' : ((s.card : ℤ) - 1) * ((s.card : ℤ) - 2)
        ≤ 2 * ∑ x ∈ s.erase M, (x : ℤ) := by
      have hcast : ((s.card - 1 : ℕ) : ℤ) = (s.card : ℤ) - 1 := by
        rw [Nat.cast_sub (by
          have : 0 < s.card := Finset.card_pos.mpr hs
          omega)]
        simp
      rw [hcast] at ih'
      convert ih' using 1
      ring
    rw [← hn, hsum]
    nlinarith [ih'', hMge', hcardpos]

/-- **Edge boxcar mass lower bound.**  A missing-lag set `missing`
inside the boxcar window (`d < H`) of size `L` pays boxcar mass at
least `L(L-1)/(2H²)`, wherever in the window it sits — in particular
concentrating at the edge `d ≈ H` does not make it invisible, it only
makes the price quadratic in `L/H`. -/
theorem edge_boxMass_lower {H : ℕ} (hH : 0 < H) {missing : Finset ℕ}
    (hmissing : ∀ d ∈ missing, d < H) :
    (missing.card : ℝ) * ((missing.card : ℝ) - 1) / (2 * H ^ 2)
      ≤ missingMass (boxWeight H) missing := by
  classical
  set s := missing.image (fun d => H - d) with hs
  have hinj : Set.InjOn (fun d => H - d) missing := by
    intro a ha b hb hab
    simp only at hab
    have haH := hmissing a ha
    have hbH := hmissing b hb
    omega
  have hcard : s.card = missing.card :=
    Finset.card_image_of_injOn hinj
  have htri := card_mul_card_sub_one_le_two_sum s
  rw [hcard] at htri
  have hsum_image : ∑ x ∈ s, (x : ℤ) = ∑ d ∈ missing, ((H - d : ℕ) : ℤ) := by
    rw [hs, Finset.sum_image]
    intro a ha b hb hab
    exact hinj ha hb hab
  rw [hsum_image] at htri
  have hmass : missingMass (boxWeight H) missing
      = (∑ d ∈ missing, ((H - d : ℕ) : ℝ)) / H ^ 2 := by
    unfold missingMass
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro d hd
    rw [boxWeight_of_lt (hmissing d hd)]
    congr 1
    rw [Nat.cast_sub (hmissing d hd).le]
  rw [hmass]
  have htri' : (missing.card : ℝ) * ((missing.card : ℝ) - 1)
      ≤ 2 * ∑ d ∈ missing, ((H - d : ℕ) : ℝ) := by
    have h2 : ((missing.card : ℤ) * ((missing.card : ℤ) - 1) : ℝ)
        ≤ ((2 * ∑ d ∈ missing, ((H - d : ℕ) : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast htri
    push_cast at h2
    exact h2
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [htri', sq_nonneg (H : ℝ), hH']

/-- **Quadratic edge pricing.**  If a kernel weight `w` is at most
`C/H` on the missing edge lags (`C ≥ 0`), then its edge missing mass
`μ` satisfies `μ² ≤ 4C² · (boxcar edge mass)`.  Contrapositive: edge
mass `μ ≥ δ > 0` forces boxcar mass `≥ δ²/(4C²)` — a uniform positive
contribution.  So in the `α`-transfer, only the tail `d ≥ H` can hide
a fixed `δ`; the edge half of the HIDE residual is closed. -/
theorem edge_mass_sq_le {H : ℕ} (hH : 0 < H) {missing : Finset ℕ}
    (hmissing : ∀ d ∈ missing, d < H) {w : ℕ → ℝ} {C : ℝ} (_hC : 0 ≤ C)
    (hw : ∀ d ∈ missing, w d ≤ C / H) (hw0 : ∀ d ∈ missing, 0 ≤ w d) :
    (missingMass w missing) ^ 2
      ≤ 4 * C ^ 2 * missingMass (boxWeight H) missing := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  set L : ℝ := (missing.card : ℝ) with hL
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  have hμ0 : 0 ≤ missingMass w missing := by
    unfold missingMass
    exact Finset.sum_nonneg hw0
  have hμ : missingMass w missing ≤ C * L / H := by
    unfold missingMass
    calc ∑ d ∈ missing, w d ≤ ∑ _d ∈ missing, C / H :=
          Finset.sum_le_sum hw
      _ = C * L / H := by
          rw [Finset.sum_const, nsmul_eq_mul, hL]
          ring
  have hbox := edge_boxMass_lower hH hmissing
  have hbox0 : 0 ≤ missingMass (boxWeight H) missing := by
    unfold missingMass
    apply Finset.sum_nonneg
    intro d hd
    rw [boxWeight_of_lt (hmissing d hd)]
    apply div_nonneg _ (by positivity)
    have hdH : (d : ℝ) ≤ H := by
      have h : d ≤ H := (hmissing d hd).le
      exact_mod_cast h
    linarith
  by_cases hL1 : L ≤ 1
  · -- At most one missing lag: boxcar mass is at least `1/H²` if any.
    rcases eq_or_lt_of_le hL0 with hLz | hLpos
    · have hcard0 : missing.card = 0 := by
        have h0 : (missing.card : ℝ) = 0 := by rw [← hL, ← hLz]
        exact_mod_cast h0
      simp [Finset.card_eq_zero.mp hcard0, missingMass]
    · have hcard1 : missing.card = 1 := by
        have h1 : (missing.card : ℝ) ≤ 1 := hL1
        have h2 : (0 : ℝ) < missing.card := hLpos
        have : missing.card ≤ 1 := by exact_mod_cast h1
        have : 0 < missing.card := by exact_mod_cast h2
        omega
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcard1
      have hdH : d < H := hmissing d (by rw [hd]; exact Finset.mem_singleton_self d)
      have hμ' : missingMass w missing ≤ C / H := by
        have := hμ
        rw [hL, hcard1] at this
        simpa using this
      have hbox' : 1 / H ^ 2 ≤ missingMass (boxWeight H) missing := by
        rw [hd]
        unfold missingMass
        rw [Finset.sum_singleton, boxWeight_of_lt hdH]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hd' : (d : ℝ) ≤ H - 1 := by
          have : d + 1 ≤ H := hdH
          have h : ((d + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast this
          push_cast at h
          linarith
        nlinarith [hd', hH']
      calc (missingMass w missing) ^ 2 ≤ (C / H) ^ 2 :=
            pow_le_pow_left₀ hμ0 hμ' 2
        _ = C ^ 2 * (1 / H ^ 2) := by ring
        _ ≤ 4 * C ^ 2 * missingMass (boxWeight H) missing := by
            have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
            nlinarith [hbox', hC2, hbox0]
  · -- `L ≥ 2` in reals (`L > 1`): `L² ≤ 2L(L-1) ≤ 4H²·boxcar`.
    have hL1 : 1 < L := lt_of_not_ge hL1
    have hL2' : 2 ≤ L := by
      have hcard : 2 ≤ missing.card := by
        by_contra h
        have hle : missing.card ≤ 1 := by omega
        have hle' : (missing.card : ℝ) ≤ 1 := by exact_mod_cast hle
        rw [hL] at hL1
        linarith
      rw [hL]
      exact_mod_cast hcard
    have hL2 : L ^ 2 ≤ 4 * H ^ 2 * missingMass (boxWeight H) missing := by
      have h1 : L * (L - 1) ≤ 2 * H ^ 2 * missingMass (boxWeight H) missing := by
        have h := hbox
        rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * H ^ 2)] at h
        nlinarith [h]
      nlinarith [h1, hL1, hL0, hL2']
    calc (missingMass w missing) ^ 2 ≤ (C * L / H) ^ 2 :=
          pow_le_pow_left₀ hμ0 hμ 2
      _ = C ^ 2 * L ^ 2 / H ^ 2 := by ring
      _ ≤ 4 * C ^ 2 * missingMass (boxWeight H) missing := by
          rw [div_le_iff₀ (by positivity : (0:ℝ) < H ^ 2)]
          nlinarith [hL2, sq_nonneg C, hbox0]

/-- **Tail HIDE is exact.**  `L` missing lags in the tail `[H, H+L)`
pay boxcar mass exactly `0` and uniform-kernel mass `L/(2H)`: no
lag-weight comparison prices the tail.  The residual after
`edge_mass_sq_le` is exactly this tail mass. -/
theorem tail_hide_mass {H L : ℕ} (_hH : 0 < H) :
    missingMass (boxWeight H) (Finset.Ico H (H + L)) = 0
      ∧ missingMass (fun _ => 1 / (2 * H : ℝ)) (Finset.Ico H (H + L))
        = L / (2 * H) := by
  constructor
  · unfold missingMass
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_Ico] at hd
    simp [boxWeight, not_lt.mpr hd.1]
  · unfold missingMass
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have : H + L - H = L := by omega
    rw [this]
    ring

#print axioms card_mul_card_sub_one_le_two_sum
#print axioms edge_boxMass_lower
#print axioms edge_mass_sq_le
#print axioms tail_hide_mass

end KernelComparability
