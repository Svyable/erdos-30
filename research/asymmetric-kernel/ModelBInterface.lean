import Init

/-! # Model B interface lemmas — two-sided asymmetric Hou–Zhao (Erdős #30)

Core-only Lean check of the exact index arithmetic and scalar steps of
`MODEL-B-IMPLICATION.md` (written proof that model B as pinned in
phase1-symmetrization §1 implies `F(N) ≤ √N + √(ab) N^{1/4} + O(1)`).

Scope, stated plainly: this file formalizes
  * both boundary block-index identities (floor division, exact `q`/`q+1`),
  * the reflection reindex `j = m-1-i`, the right-case range `q ≤ n-1`,
  * the regime partition and boundary disjointness under `N ≥ 2LH`,
  * Rat scalar steps: convex-combination covering (scaled), the `b`
    symmetric reduction, `b*H = H + E*h` (norm identity core), the energy
    coefficient `P/h = a/H`, and the final bootstrap algebra.
It does NOT formalize the full lemma: finite-sum convolution, weighted
Cauchy–Schwarz, and real asymptotics remain written-level.
No Mathlib; `import Init` only. No escapes. -/

namespace ModelB

/-! ## Nat index arithmetic -/

/-- Reflection reindex is an involution on kernel indices. -/
theorem reflect_index (m i : Nat) (hi : i < m) : m - 1 - (m - 1 - i) = i := by
  omega

/-- Left case, `t + u < h`: block index of `x + s`, `x = qh + t`, `s = ih + u`. -/
theorem left_block_index_lt (q i t u h : Nat) (hth : t + u < h) :
    (q * h + t + (i * h + u)) / h = q + i := by
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul]; omega
  · have e : (q + i + 1) * h = q * h + i * h + h := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [e]; omega

/-- Left case, `h ≤ t + u` (with `t, u < h`): block index is `q + i + 1`. -/
theorem left_block_index_ge (q i t u h : Nat) (ht : t < h) (hu : u < h)
    (hge : h ≤ t + u) :
    (q * h + t + (i * h + u)) / h = q + i + 1 := by
  apply Nat.div_eq_of_lt_le
  · have e : (q + i + 1) * h = q * h + i * h + h := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [e]; omega
  · have e : (q + i + 1 + 1) * h = q * h + i * h + h + h := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul]
    rw [e]; omega

/-- Right case, `u < t`: with `x' = N - 1 - x = qh + t`, `s = ih + u`,
`H = mh`, the distance-from-right-end block index
`⌊(H - 1 + x' - s)/h⌋` equals `q + m - i = q + 1 + (m - 1 - i)`.
This is the `R_{q+1}` term after reflection reindex. -/
theorem right_block_index_lt (m q i t u h : Nat) (hi : i < m) (ht : t < h)
    (_hu : u < h) (hut : u < t) :
    (m * h - 1 + (q * h + t) - (i * h + u)) / h = q + m - i := by
  have hih : i * h ≤ m * h := Nat.mul_le_mul_right h (Nat.le_of_lt hi)
  have hk : q + m - i = q + (m - i) := by omega
  rw [hk]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul, Nat.sub_mul]; omega
  · have e : (q + (m - i) + 1) * h = q * h + (m * h - i * h) + h := by
      rw [Nat.add_mul, Nat.add_mul, Nat.sub_mul, Nat.one_mul]
    rw [e]; omega

/-- Right case, `t ≤ u`: block index equals `q + (m - 1 - i)`.
This is the `R_q` term after reflection reindex. No shift. -/
theorem right_block_index_ge (m q i t u h : Nat) (hi : i < m) (ht : t < h)
    (hu : u < h) (htu : t ≤ u) :
    (m * h - 1 + (q * h + t) - (i * h + u)) / h = q + (m - 1 - i) := by
  have hih : i * h ≤ m * h := Nat.mul_le_mul_right h (Nat.le_of_lt hi)
  have hmh : h ≤ m * h := by
    have hmpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
    have := Nat.mul_le_mul_right h hmpos
    rwa [Nat.one_mul] at this
  have hihh : i * h + h ≤ m * h := by
    have hi1 : i + 1 ≤ m := hi
    have := Nat.mul_le_mul_right h hi1
    rwa [Nat.add_mul, Nat.one_mul] at this
  have h1 : (m - 1) * h = m * h - h := by
    rw [Nat.sub_mul, Nat.one_mul]
  have hdecomp : m * h - 1 + (q * h + t) - (i * h + u)
      = (q + (m - 1 - i)) * h + (h - 1 + t - u) := by
    rw [Nat.add_mul, Nat.sub_mul, h1]
    omega
  have hrem : h - 1 + t - u < h := by omega
  have hhpos : 0 < h := by omega
  rw [hdecomp, Nat.mul_comm (q + (m - 1 - i)) h, Nat.mul_add_div hhpos,
    Nat.div_eq_of_lt hrem, Nat.add_zero]

/-- Right-case `q` range: `x' < n*h` gives `q = x'/h < n`, i.e. `q ≤ n - 1`,
so `q, q + 1 ∈ [0, n]` — exactly the pinned range of (1R). -/
theorem right_q_lt (xp n h : Nat) (hxp : xp < n * h) : xp / h < n := by
  rw [Nat.mul_comm n h] at hxp
  exact Nat.div_lt_of_lt_mul hxp

/-- Regime partition under `N ≥ 2LH`: every `x < N` is in case 1
(`x ≤ N - LH - 1`, never reaches the right region) or case 2
(`x ≥ N - LH`, hence `x ≥ LH`, never in the left region). -/
theorem regime_partition (N L H x : Nat) (hN : 2 * (L * H) ≤ N) (hx : x < N) :
    (x ≤ N - L * H - 1 ∨ N - L * H ≤ x) ∧ (N - L * H ≤ x → L * H ≤ x) := by
  constructor <;> omega

/-- Left and right boundary regions of `J` are disjoint under `N ≥ 2LH`. -/
theorem boundary_disjoint (N L H y : Nat) (hN : 2 * (L * H) ≤ N) (hH : 1 ≤ H)
    (hl : y < L * H) (hr : N + H - 2 - y < L * H) : False := by
  omega

/-- Middle length: left `LH` + right `LH` + middle `= |J| = N + H - 1`. -/
theorem middle_length (N L H : Nat) (hN : 2 * (L * H) ≤ N) (hH : 1 ≤ H) :
    L * H + L * H + (N + H - 1 - 2 * (L * H)) = N + H - 1 := by
  omega

/-! ## Rat scalar steps -/

private theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h1) (Rat.add_le_add_left.mpr h2)

private theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) :
    a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h2 (Rat.le_trans hca h1))

private theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) :
    a < c :=
  Rat.not_le.mp (fun hca => Rat.not_le.mpr h1 (Rat.le_trans h2 hca))

/-- Convex-combination covering, scaled by `h`: counts `d = h - t` and `t`
against covering values `L0, L1 ≥ 1` give `d + t ≤ d*L0 + t*L1`.
Left case: `(d, t) = (h - t, t)`, `(L0, L1) = (L_q, L_{q+1})`;
right case: `(d, t) = (h - t, t)`, `(L0, L1) = (R_q, R_{q+1})`. -/
theorem convex_cover_scaled (d t L0 L1 : Rat) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (h0 : 1 ≤ L0) (h1 : 1 ≤ L1) : d + t ≤ d * L0 + t * L1 := by
  have e1 : d * 1 ≤ d * L0 := Rat.mul_le_mul_of_nonneg_left h0 hd
  have e2 : t * 1 ≤ t * L1 := Rat.mul_le_mul_of_nonneg_left h1 ht
  rw [Rat.mul_one] at e1
  rw [Rat.mul_one] at e2
  exact rat_add_le_add e1 e2

/-- `b` symmetric reduction, scaled by `m`: if `m*b` is the model-B
expression with `wL = wR` (both excesses `S - n`, `n = L*m`), then
`m*b = m + 2*(S - L*m)`, the Lemma 2.1 factor-2 form scaled by `m`. -/
theorem b_symmetric_reduction_scaled (m L S b : Rat)
    (hb : m * b = m + ((S - L * m) + (S - L * m))) :
    m * b = m + 2 * (S - L * m) := by
  have htwo : (2 : Rat) = 1 + 1 := by
    have e1 : (2 : Rat) = ((2 : Nat) : Rat) := rfl
    rw [e1, show (2 : Nat) = 1 + 1 from rfl, Rat.natCast_add]
    rfl
  rw [hb, htwo, Rat.add_mul, Rat.one_mul]

/-- Norm-identity core: `b = 1 + E/m` and `H = m*h` give `b*H = H + E*h`,
so `N + b*H - 1` differs from `N + H - 1` by exactly `h` times the total
boundary excess `E`. -/
theorem b_mul_H (b E m h : Rat) (hm : m ≠ 0) (hb : b = 1 + E / m) :
    b * (m * h) = m * h + E * h := by
  rw [hb, Rat.add_mul, Rat.one_mul]
  congr 1
  rw [← Rat.mul_assoc, Rat.div_mul_cancel hm]

/-- Energy coefficient: `a = m*P`, `H = m*h` give `P/h = a/H`, where
`P = Σ_r λ_r Σ_i (p_i^(r))²`. No kernel symmetry. -/
theorem energy_coeff (a P m h : Rat) (hm : m ≠ 0) (hh : h ≠ 0)
    (ha : a = m * P) : P / h = a / (m * h) := by
  rw [ha, Rat.div_def, Rat.div_def]
  have hinv : (m * h)⁻¹ = m⁻¹ * h⁻¹ := by
    apply Rat.inv_eq_of_mul_eq_one
    rw [Rat.mul_assoc, ← Rat.mul_assoc h m⁻¹ h⁻¹, Rat.mul_comm h m⁻¹,
      Rat.mul_assoc, Rat.mul_inv_cancel h hh, Rat.mul_one,
      Rat.mul_inv_cancel m hm]
  rw [hinv, Rat.mul_assoc, Rat.mul_comm P (m⁻¹ * h⁻¹), Rat.mul_assoc,
    ← Rat.mul_assoc m m⁻¹ (h⁻¹ * P), Rat.mul_inv_cancel m hm, Rat.one_mul,
    Rat.mul_comm h⁻¹ P]

/-- Final bootstrap algebra: `(k - s - γt)(k + s) ≤ C1*s + C2` with
`k ≥ 0`, `s ≥ 1`, `C1, C2 ≥ 0` implies `k ≤ s + γt + (C1 + C2)`.
Here `s = √N`, `t = N^{1/4}`, `γ = √(ab)`. -/
theorem bootstrap (k s t g C1 C2 : Rat) (hk : 0 ≤ k) (hs : 1 ≤ s)
    (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (h : (k - s - g * t) * (k + s) ≤ C1 * s + C2) :
    k ≤ s + g * t + (C1 + C2) := by
  apply Classical.byContradiction
  intro hcon
  rw [Rat.not_le] at hcon
  -- C1 + C2 < k - s - g*t
  have hgt : C1 + C2 < k - s - g * t := by
    have e : (k - s - g * t) + (s + g * t) = k := by
      simp only [Rat.sub_eq_add_neg]
      rw [Rat.add_assoc, Rat.add_comm (-(g * t)) (s + g * t),
        Rat.add_assoc s (g * t) (-(g * t)), Rat.add_neg_cancel, Rat.add_zero,
        Rat.add_assoc k (-s) s, Rat.neg_add_cancel, Rat.add_zero]
    have h2 : (C1 + C2) + (s + g * t) < (k - s - g * t) + (s + g * t) := by
      rw [e]
      have e2 : (C1 + C2) + (s + g * t) = s + g * t + (C1 + C2) := by
        rw [Rat.add_comm]
      rw [e2]; exact hcon
    exact Rat.add_lt_add_right.mp h2
  have hks : 0 < k + s := by
    have : (0 : Rat) + 1 ≤ k + s := rat_add_le_add hk hs
    rw [Rat.zero_add] at this
    exact rat_lt_of_lt_of_le (by decide) this
  have hprod : (C1 + C2) * (k + s) < (k - s - g * t) * (k + s) :=
    Rat.mul_lt_mul_of_pos_right hgt hks
  -- C1*s + C2 ≤ (C1 + C2)*(k + s)
  have hle : C1 * s + C2 ≤ (C1 + C2) * (k + s) := by
    have expand : (C1 + C2) * (k + s)
        = C1 * s + (C1 * k + (C2 * k + C2 * s)) := by
      rw [Rat.add_mul, Rat.mul_add, Rat.mul_add,
        Rat.add_comm (C1 * k) (C1 * s), Rat.add_assoc]
    rw [expand]
    apply rat_add_le_add Rat.le_refl
    have eC2 : C2 * 1 ≤ C2 * s := Rat.mul_le_mul_of_nonneg_left hs hC2
    rw [Rat.mul_one] at eC2
    have nn1 : 0 ≤ C1 * k := Rat.mul_nonneg hC1 hk
    have nn2 : 0 ≤ C2 * k := Rat.mul_nonneg hC2 hk
    have step1 : C2 ≤ C2 * k + C2 * s := by
      have : (0 : Rat) + C2 ≤ C2 * k + C2 * s := rat_add_le_add nn2 eC2
      rwa [Rat.zero_add] at this
    have step2 : (0 : Rat) + C2 ≤ C1 * k + (C2 * k + C2 * s) :=
      rat_add_le_add nn1 step1
    rwa [Rat.zero_add] at step2
  exact Rat.lt_irrefl (rat_lt_of_lt_of_le (rat_lt_of_le_of_lt hle hprod) h)

end ModelB

#print axioms ModelB.reflect_index
#print axioms ModelB.left_block_index_lt
#print axioms ModelB.left_block_index_ge
#print axioms ModelB.right_block_index_lt
#print axioms ModelB.right_block_index_ge
#print axioms ModelB.right_q_lt
#print axioms ModelB.regime_partition
#print axioms ModelB.boundary_disjoint
#print axioms ModelB.middle_length
#print axioms ModelB.convex_cover_scaled
#print axioms ModelB.b_symmetric_reduction_scaled
#print axioms ModelB.b_mul_H
#print axioms ModelB.energy_coeff
#print axioms ModelB.bootstrap
