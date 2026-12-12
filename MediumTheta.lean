import PrimeNumberTheoremAnd.MediumPNT

open Filter Asymptotics Real
open scoped Topology Chebyshev

/-!
# θ(x) ~ x from the medium PNT

`MediumPNT` (vendored from AlexKontorovich/PrimeNumberTheoremAnd,
`PrimeNumberTheoremAnd/MediumPNT.lean`, sorry-free, standard axioms) gives
ψ(x) = x + O(x · exp(-c (log x)^(1/10))). From this we get ψ ~ id, and then
θ ~ id by the same ψ - θ estimate used in that repo's `Consequences.lean`
(`|ψ(x) - θ(x)| ≤ 2√x · log x = o(x)`).
-/

/-- ψ(x) ~ x, from the quantitative medium PNT. -/
lemma psi_asymptotic : Chebyshev.psi ~[atTop] (fun x : ℝ => x) := by
  obtain ⟨c, hc, hO⟩ := MediumPNT
  have hexp : Tendsto (fun x : ℝ => Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))
      atTop (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
        Real.tendsto_log_atTop
    have hmul : Tendsto (fun x : ℝ => c * (Real.log x) ^ ((1 : ℝ) / 10)) atTop atTop :=
      hlog.const_mul_atTop hc
    have hneg : Tendsto (fun x : ℝ => -c * (Real.log x) ^ ((1 : ℝ) / 10)) atTop atBot := by
      simpa only [neg_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp hmul
    exact Real.tendsto_exp_atBot.comp hneg
  have hsmall : (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)))
      =o[atTop] _root_.id := by
    rw [Asymptotics.isLittleO_iff]
    intro d hd
    filter_upwards [eventually_gt_atTop (0 : ℝ), hexp.eventually (Iio_mem_nhds hd)]
      with x hx0 hxe
    have hle : Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10)) ≤ d := hxe.le
    simp only [_root_.id]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0.le,
      abs_of_nonneg (Real.exp_nonneg _)]
    calc x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 10))
        ≤ x * d := mul_le_mul_of_nonneg_left hle hx0.le
      _ = d * x := mul_comm _ _
  have hsub : (Chebyshev.psi - _root_.id) =o[atTop] _root_.id :=
    hO.trans_isLittleO hsmall
  exact hsub.isEquivalent

/-- If u ~ v and w - u = o(v) then w ~ v. (From PNT repo `Consequences.lean`.) -/
theorem Asymptotics.IsEquivalent.add_isLittleO' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (w - u) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← add_sub_cancel u w]
  exact add_isLittleO huv hwu

/-- If u ~ v and u - w = o(v) then w ~ v. (From PNT repo `Consequences.lean`.) -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

/-- `√x · log x = o(x)` as `x → ∞`. (From PNT repo `Consequences.lean`.) -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

/-- The prime number theorem in the form θ(x) ~ x. -/
theorem theta_asymptotic : Chebyshev.theta ~[atTop] _root_.id := by
  refine psi_asymptotic.add_isLittleO''
    (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

#print axioms theta_asymptotic
