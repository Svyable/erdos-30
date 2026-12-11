import MediumTheta

open Filter Asymptotics Real
open scoped Topology

/-!
# Prime gaps are o(x)

Derived from `theta_asymptotic : θ ~[atTop] id` (the prime number theorem
in the form θ(x) ~ x, proved in `MediumTheta.lean` from the vendored
`MediumPNT` of AlexKontorovich/PrimeNumberTheoremAnd).

The statement: for every ε > 0, eventually (for all large x) there is a prime
p with (1 - ε) * x < p ≤ x.
-/

/-- θ(x) - θ(y) as a sum over the primes in (y, x]. -/
lemma theta_sub_theta {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    Chebyshev.theta x - Chebyshev.theta y =
      ∑ p ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊ with p.Prime, Real.log p := by
  have hle : ⌊y⌋₊ ≤ ⌊x⌋₊ := Nat.floor_mono h
  have hdisj : Disjoint (Finset.Ioc 0 ⌊y⌋₊) (Finset.Ioc ⌊y⌋₊ ⌊x⌋₊) := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_Ioc] at ha1 ha2
    omega
  unfold Chebyshev.theta
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) hle, Finset.filter_union,
    Finset.sum_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
    add_sub_cancel_left]

/-- θ(x) / x → 1. -/
lemma theta_ratio_tendsto :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) := by
  have hz : ∀ᶠ x : ℝ in atTop, (id x : ℝ) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact ne_of_gt hx
  have h := (Asymptotics.isEquivalent_iff_tendsto_one (u := Chebyshev.theta) (v := id) hz).mp
    theta_asymptotic
  exact h.congr' (Filter.Eventually.of_forall fun x => by simp [Pi.div_apply])

/-- The ratio (θ(x) - θ((1-ε)x)) / x → ε. -/
lemma theta_diff_ratio_tendsto {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    Tendsto (fun x : ℝ => (Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x)) / x)
      atTop (𝓝 ε) := by
  have h1 : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1) :=
    theta_ratio_tendsto
  have hmul : Tendsto (fun x : ℝ => (1 - ε) * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : (0 : ℝ) < 1 - ε)
  have h2 : Tendsto (fun x : ℝ => Chebyshev.theta ((1 - ε) * x) / ((1 - ε) * x))
      atTop (𝓝 1) := theta_ratio_tendsto.comp hmul
  have h3 : Tendsto
      (fun x : ℝ => (1 - ε) * (Chebyshev.theta ((1 - ε) * x) / ((1 - ε) * x)))
      atTop (𝓝 ((1 - ε) * 1)) := h2.const_mul (1 - ε)
  have h4 : Tendsto
      (fun x : ℝ => Chebyshev.theta x / x -
        (1 - ε) * (Chebyshev.theta ((1 - ε) * x) / ((1 - ε) * x)))
      atTop (𝓝 (1 - (1 - ε) * 1)) := h1.sub h3
  have heq : (fun x : ℝ => Chebyshev.theta x / x -
        (1 - ε) * (Chebyshev.theta ((1 - ε) * x) / ((1 - ε) * x)))
      =ᶠ[atTop]
        (fun x : ℝ => (Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x)) / x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx' : (x : ℝ) ≠ 0 := ne_of_gt hx
    have hε'' : (1 - ε : ℝ) ≠ 0 := ne_of_gt (by linarith)
    rw [← mul_div_assoc, mul_div_mul_left _ _ hε'', ← sub_div]
  rw [show (1 : ℝ) - (1 - ε) * 1 = ε by ring] at h4
  exact h4.congr' heq

/-- Prime gaps are o(x), for ε < 1. -/
lemma prime_gap_aux {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have hlim := theta_diff_ratio_tendsto hε0 hε1
  have hev : ∀ᶠ x : ℝ in atTop,
      (ε / 2 : ℝ) < (Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x)) / x :=
    (tendsto_order.1 hlim).1 (ε / 2) (by linarith : ε / 2 < ε)
  filter_upwards [hev, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  have hx0 : (0 : ℝ) ≤ (1 - ε) * x := by positivity
  have hle : (1 - ε) * x ≤ x := by
    have : (1 - ε) * x ≤ 1 * x := by
      apply mul_le_mul_of_nonneg_right _ hxpos.le
      linarith
    simpa using this
  have hpos : 0 < Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x) := by
    have h2 : (ε / 2) * x < Chebyshev.theta x - Chebyshev.theta ((1 - ε) * x) :=
      (lt_div_iff₀ hxpos).mp hx
    have h3 : (0 : ℝ) < (ε / 2) * x := mul_pos (by linarith) hxpos
    linarith
  have hsum : 0 < ∑ p ∈ Finset.Ioc ⌊(1 - ε) * x⌋₊ ⌊x⌋₊ with p.Prime, Real.log p := by
    rw [← theta_sub_theta hx0 hle]
    exact hpos
  have hnonneg : ∀ p ∈ (Finset.Ioc ⌊(1 - ε) * x⌋₊ ⌊x⌋₊).filter Nat.Prime,
      (0 : ℝ) ≤ Real.log p := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
  have hne : ¬ ∀ p ∈ (Finset.Ioc ⌊(1 - ε) * x⌋₊ ⌊x⌋₊).filter Nat.Prime,
      Real.log p = 0 := by
    rw [← Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    exact ne_of_gt hsum
  push_neg at hne
  obtain ⟨p, hp, hplog⟩ := hne
  have hpmem : p ∈ Finset.Ioc ⌊(1 - ε) * x⌋₊ ⌊x⌋₊ ∧ p.Prime :=
    Finset.mem_filter.mp hp
  refine ⟨p, hpmem.2, ?_, ?_⟩
  · have := hpmem.1
    simp only [Finset.mem_Ioc] at this
    exact (Nat.floor_lt hx0).mp this.1
  · have := hpmem.1
    simp only [Finset.mem_Ioc] at this
    by_cases hp0 : p = 0
    · subst hp0
      exact absurd hpmem.2 Nat.not_prime_zero
    · exact (Nat.le_floor_iff' hp0).mp this.2

/-- **Prime gaps are o(x).** For every ε > 0, eventually there is a prime
in the interval ((1 - ε) * x, x]. -/
theorem prime_gap_o (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ (1 - ε) * x < (p : ℝ) ∧ (p : ℝ) ≤ x := by
  have h0 : (0 : ℝ) < min ε (1 / 2) := lt_min hε (by norm_num)
  have h1 : min ε (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h := prime_gap_aux h0 h1
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with x hx hxpos
  obtain ⟨p, hp, h1p, h2p⟩ := hx
  refine ⟨p, hp, lt_of_le_of_lt ?_ h1p, h2p⟩
  have hle : (1 - ε) * x ≤ (1 - min ε (1 / 2)) * x :=
    mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (1 / 2 : ℝ)]) hxpos.le
  exact hle

#print axioms prime_gap_o
