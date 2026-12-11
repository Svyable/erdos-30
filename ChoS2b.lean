/-
  Erdős Problem #30 — Carter–Hunter–O'Bryant §2 hand-verifiable bound (part 2).

  This file continues `ChoS2.lean` (ETSSE + finitary Corollary 1.2) with the
  §2 argument: two windows, two levels, cutoffs `w₁, w₂`, and the linear
  dichotomy, giving the finitary diameter bound
  `diam ≥ k² − 1.99058·k^{3/2} − 70·k`, and the Prop. 1.3 inversion to
  `h(N) ≤ √N + 0.99529·N^{1/4} + C`.

  PINNED STATEMENT (Svyable-only variant — NOT the formal-conjectures variant):
  ```
  ∃ C : ℝ, ∀ᶠ N in atTop,
    (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99529 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C
  ```
  where `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)`.
  It does NOT close the fc variant `carter_hunter_obryant` (0.98183).

  Parameters (paper §2): `τ = 1.07950`, `α₁ = 0.72720`, `α₂ = 1.31609`,
  `c = 0.86838`. Note the paper's right-hand sums in the bound-(2) derivation
  are stated with `T` where `T'` belongs (the ranges would overflow the
  `V(T')` summation range); we use the mirror-correct ranges
  `[max+T'+1−v₂T, max−v₁T]` and `[max+T'+1−v₁T, max+T']`, whose counts
  agree with the paper's final formula.
-/
module

public import ChoS2
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter Finset

namespace Erdos30

/-! ### Shift / reflection invariance of `IsSidon` -/

/-- Shift-invariance of `IsSidon` for integer sets. -/
lemma IsSidon_image_add (A : Finset ℤ) (c : ℤ) (h : IsSidon (A : Set ℤ)) :
    IsSidon ((A.image (· + c) : Finset ℤ) : Set ℤ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  rw [Finset.coe_image] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  dsimp only at hsum
  have hsum' : a₁ + a₂ = b₁ + b₂ := by omega
  have hsid := h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
  rcases hsid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- Reflection-invariance of `IsSidon` for integer sets. -/
lemma IsSidon_image_reflect (A : Finset ℤ) (d : ℤ) (h : IsSidon (A : Set ℤ)) :
    IsSidon ((A.image (fun a => d - a) : Finset ℤ) : Set ℤ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  rw [Finset.coe_image] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  dsimp only at hsum
  have hsum' : a₁ + a₂ = b₁ + b₂ := by omega
  have hsid := h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
  rcases hsid with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨by rw [h1], by rw [h2]⟩
  · exact Or.inr ⟨by rw [h1], by rw [h2]⟩

/-- Shift-invariance of `IsSidon` for natural sets, shifting `B ⊆ [m, ∞)`
to `B - m + 1 ⊆ [1, ∞)`. -/
lemma IsSidon_image_sub_one (B : Finset ℕ) (m : ℕ) (hB : ∀ b ∈ B, m ≤ b)
    (h : IsSidon (B : Set ℕ)) :
    IsSidon ((B.image (· - m + 1) : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  rw [Finset.coe_image] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a₁, ha₁, rfl⟩ := hi₁
  obtain ⟨b₁, hb₁, rfl⟩ := hj₁
  obtain ⟨a₂, ha₂, rfl⟩ := hi₂
  obtain ⟨b₂, hb₂, rfl⟩ := hj₂
  have g1 := hB a₁ ha₁
  have g2 := hB b₁ hb₁
  have g3 := hB a₂ ha₂
  have g4 := hB b₂ hb₂
  dsimp only at hsum
  have hsum' : a₁ + a₂ = b₁ + b₂ := by omega
  have hsid := h a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ hsum'
  rcases hsid with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · exact Or.inl ⟨by rw [h1'], by rw [h2']⟩
  · exact Or.inr ⟨by rw [h1'], by rw [h2']⟩

/-! ### Diameter lower bound from Lindström (the `Ā ≤ τ√k + O(1)` input) -/

/-- Inverting Lindström: a `k`-element Sidon set has diameter at least
`k² − 2k^{3/2} − 2k − 1` (with `u = √k`). -/
lemma nat_diam_lower (B : Finset ℕ) (hBne : B.Nonempty) (hSidon : IsSidon (B : Set ℕ))
    (hk : 16 ≤ B.card) :
    (B.card : ℝ).sqrt ^ 4 - 2 * (B.card : ℝ).sqrt ^ 3
      - 2 * (B.card : ℝ).sqrt ^ 2 - 1
      ≤ ((B.max' hBne - B.min' hBne : ℕ) : ℝ) := by
  set m := B.min' hBne with hm_def
  set M := B.max' hBne with hM_def
  set k : ℝ := (B.card : ℝ) with hk_def
  set u : ℝ := k.sqrt with hu_def
  have hk1 : (1 : ℝ) ≤ k := by
    rw [hk_def]; exact_mod_cast (by omega : 1 ≤ B.card)
  have hk16 : (16 : ℝ) ≤ k := by
    rw [hk_def]; exact_mod_cast hk
  have hu4 : (4 : ℝ) ≤ u := by
    have h := Real.sqrt_le_sqrt hk16
    have h4 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [hu_def, ← h4]
    exact h
  have hu0 : (0 : ℝ) ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = k := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ k)
  have hmM : m ≤ M := by
    obtain ⟨a, ha⟩ := hBne
    have h1 : m ≤ a := by
      rw [hm_def]; exact Finset.min'_le B a ha
    have h2 : a ≤ M := by
      rw [hM_def]; exact Finset.le_max' B a ha
    omega
  -- Shifted set `B' = B - m + 1 ⊆ [1, M - m + 1]`, still Sidon.
  set B' := B.image (· - m + 1) with hB'_def
  have hcard' : B'.card = B.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have hma : m ≤ a := by
      rw [hm_def]; exact Finset.min'_le B a ha
    have hmb : m ≤ b := by
      rw [hm_def]; exact Finset.min'_le B b hb
    dsimp only at hab
    omega
  have hsub' : B' ⊆ Finset.Icc 1 (M - m + 1) := by
    intro x hx
    rw [hB'_def, Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    have hma : m ≤ a := by
      rw [hm_def]; exact Finset.min'_le B a ha
    have haM : a ≤ M := by
      rw [hM_def]; exact Finset.le_max' B a ha
    rw [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  have hSidon' : IsSidon (B' : Set ℕ) :=
    IsSidon_image_sub_one B m (fun b hb => by
      rw [hm_def]; exact Finset.min'_le B b hb) hSidon
  have hL := sidon_card_le_lindstrom (M - m + 1) B' hsub' hSidon'
  rw [hcard'] at hL
  -- `D = M - m + 1` as a real.
  set D : ℝ := ((M - m + 1 : ℕ) : ℝ) with hD_def
  have hDcast : D = ((M - m : ℕ) : ℝ) + 1 := by
    rw [hD_def]; push_cast; ring
  have hDge : (0 : ℝ) ≤ D := by positivity
  by_contra hcon
  push_neg at hcon
  have hDlt : D < u ^ 4 - 2 * u ^ 3 - 2 * u ^ 2 := by
    rw [hDcast]; linarith only [hcon]
  have huu : (0 : ℝ) ≤ u ^ 2 - u - 1 := by nlinarith only [hu4]
  have hsqD : D < (u ^ 2 - u - 1) ^ 2 := by nlinarith only [hDlt, hu4]
  have hsqrtD : Real.sqrt D < u ^ 2 - u - 1 := by
    have h := Real.sqrt_lt_sqrt hDge hsqD
    rwa [Real.sqrt_sq huu] at h
  have hq2 : (D ^ (4⁻¹ : ℝ)) ^ 2 = Real.sqrt D := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hDge, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hq : D ^ (4⁻¹ : ℝ) < u := by
    have hpos : (0 : ℝ) ≤ D ^ (4⁻¹ : ℝ) := Real.rpow_nonneg hDge _
    have hlt : (D ^ (4⁻¹ : ℝ)) ^ 2 < u ^ 2 := by
      rw [hq2]; nlinarith only [hsqrtD, hu4]
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hlt
    rwa [Real.sqrt_sq hpos, Real.sqrt_sq (show (0 : ℝ) ≤ u by positivity)] at h
  linarith only [hL, hsqrtD, hq, hu2]

/-! ### Mean bounds (`Ā ≈ τ√k`, `Ā' ≈ cτ√k`) -/

/-- Lower bound on the window mean `Ā = kT/(T+d)`: `Ā ≥ τu − τ²`,
given `d ≤ k²` and `τu³ ≤ T ≤ τu³ + 1`. -/
lemma mean_lower (A : Finset ℤ) (T : ℕ) (d : ℤ) (k u τ : ℝ)
    (hk : (A.card : ℝ) = k) (hu2 : u ^ 2 = k)
    (hτ : 0 < τ) (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 2)
    (hTlo : τ * u ^ 3 ≤ (T : ℝ)) (hThi : (T : ℝ) ≤ τ * u ^ 3 + 1)
    (hdhi : (d : ℝ) ≤ k ^ 2) (hd : 0 ≤ d) (hu : 1 ≤ u) (hτu : τ ≤ u) :
    τ * u - τ ^ 2 ≤ (A.card : ℝ) * T / ((T : ℝ) + d) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : (0 : ℝ) < τ * u ^ 3 := by positivity
    linarith only [hTlo, this]
  have hden : (0 : ℝ) < (T : ℝ) + d := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hTpos, hd0]
  have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
  have hfac : (0 : ℝ) ≤ τ * u - τ ^ 2 := by
    have h1 : τ * (u - τ) ≥ 0 := mul_nonneg (le_of_lt hτ) (by linarith only [hτu])
    nlinarith only [h1]
  have hpoly : (τ * u - τ ^ 2) * (τ * u ^ 3 + 1 + u ^ 4) ≤ τ * u ^ 5 := by
    have htu : (1 : ℝ) ≤ τ * u := by
      calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ τ * u := mul_le_mul hτ1 hu (by norm_num) (by linarith only [hτ])
    have e1 : (0 : ℝ) ≤ τ ^ 2 * u ^ 2 - 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr htu)
        (show (0 : ℝ) ≤ τ * u + 1 by
          have h1 : (0 : ℝ) ≤ τ * u := mul_nonneg (le_of_lt hτ) (by linarith only [hu])
          linarith only [h1])]
    nlinarith only [mul_nonneg (show (0 : ℝ) ≤ τ * u by positivity) e1]
  rw [le_div_iff₀ hden]
  calc (τ * u - τ ^ 2) * ((T : ℝ) + d)
      ≤ (τ * u - τ ^ 2) * (τ * u ^ 3 + 1 + u ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hfac
        linarith only [hThi, hdhi, hkk]
    _ ≤ τ * u ^ 5 := hpoly
    _ = u ^ 2 * (τ * u ^ 3) := by ring
    _ ≤ u ^ 2 * (T : ℝ) := mul_le_mul_of_nonneg_left hTlo (sq_nonneg _)
    _ = (A.card : ℝ) * (T : ℝ) := by rw [hu2, hk]

/-- Upper bound on the window mean: `Ā ≤ τu + 4`, given the Lindström
diameter lower bound `d ≥ k² − 2u³ − 2u² − 1`. -/
lemma mean_upper (A : Finset ℤ) (T : ℕ) (d : ℤ) (k u τ : ℝ)
    (hk : (A.card : ℝ) = k) (hu2 : u ^ 2 = k)
    (hτ : 0 < τ) (hτ1 : 1 ≤ τ) (hτ2 : τ ≤ 2)
    (hTlo : τ * u ^ 3 ≤ (T : ℝ)) (hThi : (T : ℝ) ≤ τ * u ^ 3 + 1)
    (hdlo : k ^ 2 - 2 * u ^ 3 - 2 * u ^ 2 - 1 ≤ (d : ℝ)) (hd : 0 ≤ d)
    (hu4 : 4 ≤ u) :
    (A.card : ℝ) * T / ((T : ℝ) + d) ≤ τ * u + 4 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := by
    have : (0 : ℝ) < τ * u ^ 3 := by positivity
    linarith only [hTlo, this]
  have hden : (0 : ℝ) < (T : ℝ) + d := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hTpos, hd0]
  have hpoly2 : τ * u ^ 5 + u ^ 2
      ≤ (τ * u + 4) * (u ^ 4 + (τ - 2) * u ^ 3 - 2 * u ^ 2 - 1) := by
    nlinarith only [hu4, hτ1, hτ2, sq_nonneg (τ - 1),
      mul_nonneg (sub_nonneg.mpr hu4) (show (0 : ℝ) ≤ u ^ 3 by positivity),
      mul_nonneg (sub_nonneg.mpr hu4) (show (0 : ℝ) ≤ u ^ 2 by positivity),
      mul_nonneg (sub_nonneg.mpr hu4) (show (0 : ℝ) ≤ u by positivity),
      mul_nonneg (sub_nonneg.mpr hτ1) (show (0 : ℝ) ≤ u ^ 3 by positivity),
      mul_nonneg (show (0 : ℝ) ≤ 2 - τ by linarith only [hτ2])
        (show (0 : ℝ) ≤ u by positivity)]
  rw [div_le_iff₀ hden]
  calc (A.card : ℝ) * (T : ℝ) = k * (T : ℝ) := by rw [hk]
    _ ≤ k * (τ * u ^ 3 + 1) :=
        mul_le_mul_of_nonneg_left hThi (by rw [← hu2]; exact sq_nonneg u)
    _ = τ * u ^ 5 + u ^ 2 := by rw [← hu2]; ring
    _ ≤ (τ * u + 4) * (u ^ 4 + (τ - 2) * u ^ 3 - 2 * u ^ 2 - 1) := hpoly2
    _ ≤ (τ * u + 4) * ((T : ℝ) + d) := by
        apply mul_le_mul_of_nonneg_left _ (by
          have h1 : (0 : ℝ) ≤ τ * u := mul_nonneg (le_of_lt hτ) (by linarith only [hu4])
          linarith only [h1])
        have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
        linarith only [hTlo, hdlo, hkk]

/-- Lower bound on the second-window mean `Ā' = kT'/(T'+d)`:
`Ā' ≥ cτu − 3`, given `cτu³ ≤ T' ≤ cτu³ + 2` and `d ≤ k²`. -/
lemma mean_lower_second (A : Finset ℤ) (T' : ℕ) (d : ℤ) (k u : ℝ)
    (hk : (A.card : ℝ) = k) (hu2 : u ^ 2 = k)
    (hT'lo : (0.86838 : ℝ) * (1.07950 : ℝ) * u ^ 3 ≤ (T' : ℝ))
    (hT'hi : (T' : ℝ) ≤ (0.86838 : ℝ) * (1.07950 : ℝ) * u ^ 3 + 2)
    (hdhi : (d : ℝ) ≤ k ^ 2) (hd : 0 ≤ d) (hu4 : 4 ≤ u) :
    (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3
      ≤ (A.card : ℝ) * T' / ((T' : ℝ) + d) := by
  set a : ℝ := (0.86838 : ℝ) * (1.07950 : ℝ) with ha_def
  have ha : a = 0.93741621 := by norm_num [ha_def]
  have ha0 : (0 : ℝ) < a := by rw [ha]; norm_num
  have ha1 : a ≤ 1 := by rw [ha]; norm_num
  have ha2 : a ^ 2 ≤ 3 := by rw [ha]; norm_num
  have hT'pos : (0 : ℝ) < (T' : ℝ) := by
    have : (0 : ℝ) < a * u ^ 3 := by positivity
    linarith only [hT'lo, this]
  have hden : (0 : ℝ) < (T' : ℝ) + d := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith only [hT'pos, hd0]
  have hfac : (0 : ℝ) ≤ a * u - 3 := by
    have h1 : (4 : ℝ) * a ≤ a * u := by
      rw [mul_comm (4 : ℝ) a]
      exact mul_le_mul_of_nonneg_left hu4 (le_of_lt ha0)
    have h2 : (3 : ℝ) ≤ 4 * a := by rw [ha]; norm_num
    linarith only [h1, h2]
  have hpoly : (a * u - 3) * (a * u ^ 3 + 2 + u ^ 4) ≤ a * u ^ 5 := by
    have ha2' : a ^ 2 ≤ 1 := by rw [ha]; norm_num
    have e : a * u ^ 5 - (a * u - 3) * (a * u ^ 3 + 2 + u ^ 4)
        = (3 - a ^ 2) * u ^ 4 + 3 * a * u ^ 3 - 2 * a * u + 6 := by ring
    have h5 : (0 : ℝ) ≤ (3 - a ^ 2) * u ^ 4 - 2 * u ^ 4 := by
      have h6 : (2 : ℝ) * u ^ 4 ≤ (3 - a ^ 2) * u ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [ha2']
      linarith only [h6]
    have h2 : (0 : ℝ) ≤ 3 * a * u ^ 3 := by positivity
    have h3 : (0 : ℝ) ≤ 2 * u - 2 * a * u := by
      have h7 : a * u ≤ u := by
        calc a * u ≤ 1 * u := mul_le_mul_of_nonneg_right ha1 (by linarith only [hu4])
        _ = u := one_mul u
      linarith only [h7]
    have h6 : (0 : ℝ) ≤ 2 * u ^ 4 - 2 * u + 6 := by
      have h9 : u ≤ u ^ 4 := by
        have h10 : (1 : ℝ) ≤ u ^ 3 := one_le_pow₀ (by linarith only [hu4])
        calc u = u * 1 := by ring
        _ ≤ u * u ^ 3 := mul_le_mul_of_nonneg_left h10 (by linarith only [hu4])
        _ = u ^ 4 := by ring
      have h8 : (2 : ℝ) * u ≤ 2 * u ^ 4 := by linarith only [h9]
      linarith only [h8]
    linarith only [e, h5, h2, h3, h6]
  rw [le_div_iff₀ hden]
  calc (a * u - 3) * ((T' : ℝ) + d)
      ≤ (a * u - 3) * (a * u ^ 3 + 2 + u ^ 4) := by
        apply mul_le_mul_of_nonneg_left _ hfac
        have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
        linarith only [hT'hi, hdhi, hkk]
    _ ≤ a * u ^ 5 := hpoly
    _ = u ^ 2 * (a * u ^ 3) := by ring
    _ ≤ u ^ 2 * (T' : ℝ) := mul_le_mul_of_nonneg_left hT'lo (sq_nonneg _)
    _ = (A.card : ℝ) * (T' : ℝ) := by rw [hu2, hk]
/-! ### Window-count API for the cutoffs -/

/-- Iterated left-monotonicity of window counts. -/
lemma winCount_mono_left' (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) {i j : ℤ} (hj : 1 ≤ j) (hji : j ≤ i) (hi : i ≤ (T : ℤ)) :
    winCount A T j ≤ winCount A T i := by
  revert hi
  induction i, hji using Int.le_induction with
  | base =>
    intro _
    exact le_rfl
  | succ n hn ih =>
    intro hi
    have hle : winCount A T n ≤ winCount A T (n + 1) :=
      winCount_mono_left A T hT hA0 (by omega)
    exact le_trans (ih (by omega)) hle

/-- Iterated right-antimonotonicity of window counts. -/
lemma winCount_antimono_right' (A : Finset ℤ) (T : ℕ) (hT : 0 < T) (d : ℤ)
    (hAd : ∀ a ∈ A, a ≤ d) {i j : ℤ} (hj : d < j) (hji : j ≤ i)
    (hi : i ≤ d + (T : ℤ)) :
    winCount A T i ≤ winCount A T j := by
  revert hi
  induction i, hji using Int.le_induction with
  | base =>
    intro _
    exact le_rfl
  | succ n hn ih =>
    intro _
    have hle : winCount A T (n + 1) ≤ winCount A T n :=
      winCount_antimono_right A T hT d hAd (by omega)
    exact le_trans hle (ih (by omega))

/-- The window count as a sum of indicators over `A` (natural version). -/
lemma winCount_eq_sum_indicator_nat (A : Finset ℤ) (T : ℕ) (i : ℤ) :
    winCount A T i = ∑ a ∈ A, (if a ∈ Finset.Ico (i - (T : ℤ)) i then 1 else 0) := by
  rw [winCount_eq_card_filter, Finset.card_filter]

/-- Window-difference identity: for `i ≤ T`, the `T'`-window count is the
difference of two `T`-window counts (the overhanging piece is empty since
`𝒜 ⊆ [0, ∞)` and `i − T ≤ 0`). -/
lemma winCount_sub (A : Finset ℤ) (T T' : ℕ) (hT'T : T' ≤ T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) {i : ℤ} (hi : i ≤ (T : ℤ)) :
    (winCount A T' i : ℤ)
      = (winCount A T i : ℤ) - (winCount A T (i - (T' : ℤ)) : ℤ) := by
  have hsum : winCount A T i = winCount A T' i + winCount A T (i - (T' : ℤ)) := by
    rw [winCount_eq_sum_indicator_nat, winCount_eq_sum_indicator_nat,
      winCount_eq_sum_indicator_nat, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    have ha0 := hA0 a ha
    by_cases h1 : a ∈ Finset.Ico (i - (T : ℤ)) i <;>
      by_cases h2 : a ∈ Finset.Ico (i - (T' : ℤ)) i <;>
        by_cases h3 : a ∈ Finset.Ico (i - (T' : ℤ) - (T : ℤ)) (i - (T' : ℤ))
    all_goals simp only [h1, h2, h3, if_true, if_false]
    all_goals simp only [Finset.mem_Ico] at h1 h2 h3
    all_goals omega
  have hcast : ((winCount A T i : ℕ) : ℤ)
      = ((winCount A T' i : ℕ) : ℤ) + ((winCount A T (i - (T' : ℤ)) : ℕ) : ℤ) := by
    exact_mod_cast hsum
  omega

/-- A smaller window counts fewer elements. -/
lemma winCount_mono_window (A : Finset ℤ) (T T' : ℕ) (hT'T : T' ≤ T) (i : ℤ) :
    (winCount A T' i : ℝ) ≤ (winCount A T i : ℝ) := by
  have hsub : (Finset.Ico (i - (T' : ℤ)) i).filter (· ∈ A)
      ⊆ (Finset.Ico (i - (T : ℤ)) i).filter (· ∈ A) := by
    intro x hx
    rw [Finset.mem_filter, Finset.mem_Ico] at hx ⊢
    exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩
  unfold winCount
  exact_mod_cast Finset.card_le_card hsub

/-- Number of `i ∈ [1, T]` with window count below `α·mean`. -/
noncomputable def lowCountL (A : Finset ℤ) (T : ℕ) (mean α : ℝ) : ℕ :=
  ((Finset.Ico (1 : ℤ) (T + 1)).filter (fun i => (winCount A T i : ℝ) < α * mean)).card

/-- Below the cutoff, the window count is below the level. -/
lemma winCount_lt_of_le_lowCountL (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (mean α : ℝ) {i : ℤ} (hi1 : 1 ≤ i)
    (hi : i ≤ (lowCountL A T mean α : ℤ)) :
    (winCount A T i : ℝ) < α * mean := by
  by_contra hcon
  push_neg at hcon
  have hsub : (Finset.Ico (1 : ℤ) (T + 1)).filter
        (fun j => (winCount A T j : ℝ) < α * mean)
      ⊆ Finset.Ico (1 : ℤ) i := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    rw [Finset.mem_Ico]
    refine ⟨hj.1.1, ?_⟩
    by_contra hjge
    push_neg at hjge
    have hle : winCount A T i ≤ winCount A T j :=
      winCount_mono_left' A T hT hA0 hi1 hjge (by omega)
    have hle' : (winCount A T i : ℝ) ≤ (winCount A T j : ℝ) := by exact_mod_cast hle
    linarith only [hle', hcon, hj.2]
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ico] at hcard
  have hcard' : lowCountL A T mean α ≤ (i - 1).toNat := hcard
  have h1 : ((i - 1).toNat : ℤ) = i - 1 := Int.toNat_of_nonneg (by omega)
  have h2 : (lowCountL A T mean α : ℤ) ≤ i - 1 := by
    have h3 : (lowCountL A T mean α : ℤ) ≤ ((i - 1).toNat : ℤ) := by exact_mod_cast hcard'
    rwa [h1] at h3
  linarith only [hi, h2]

/-- Above the cutoff, the window count is at least the level. -/
lemma winCount_ge_of_gt_lowCountL (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (mean α : ℝ) {i : ℤ} (hiT : i ≤ (T : ℤ))
    (hi : (lowCountL A T mean α : ℤ) < i) :
    α * mean ≤ (winCount A T i : ℝ) := by
  by_contra hcon
  push_neg at hcon
  have hsub : Finset.Ico (1 : ℤ) (i + 1)
      ⊆ (Finset.Ico (1 : ℤ) (T + 1)).filter
          (fun j => (winCount A T j : ℝ) < α * mean) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj.1, by omega⟩, ?_⟩
    have hle : winCount A T j ≤ winCount A T i :=
      winCount_mono_left' A T hT hA0 hj.1 (by omega : j ≤ i) hiT
    have hle' : (winCount A T j : ℝ) ≤ (winCount A T i : ℝ) := by exact_mod_cast hle
    linarith only [hle', hcon]
  have hcard := Finset.card_le_card hsub
  rw [Int.card_Ico] at hcard
  have hcard' : (i + 1 - 1).toNat ≤ lowCountL A T mean α := hcard
  have h1 : ((i + 1 - 1).toNat : ℤ) = i := by
    rw [show i + 1 - 1 = i by ring]
    exact Int.toNat_of_nonneg (by
      have : (0 : ℤ) ≤ (lowCountL A T mean α : ℤ) := by positivity
      linarith only [hi, this])
  have h2 : (i : ℤ) ≤ (lowCountL A T mean α : ℤ) := by
    have h3 : ((i + 1 - 1).toNat : ℤ) ≤ (lowCountL A T mean α : ℤ) := by
      exact_mod_cast hcard'
    rwa [h1] at h3
  linarith only [hi, h2]

/-- Mirror identity for window counts under reflection `a ↦ d − a`. -/
lemma winCount_reflect (A : Finset ℤ) (T : ℕ) (d : ℤ) (j : ℤ) :
    winCount (A.image (fun a => d - a)) T j = winCount A T (d + (T : ℤ) + 1 - j) := by
  have hinterval : d + (T : ℤ) + 1 - j - (T : ℤ) = d + 1 - j := by ring
  have hinj : Function.Injective (fun a : ℤ => d - a) := by
    intro x y hxy
    dsimp only at hxy
    omega
  have hset : (Finset.Ico (j - (T : ℤ)) j).filter (· ∈ A.image (fun a => d - a))
      = ((Finset.Ico (d + 1 - j) (d + (T : ℤ) + 1 - j)).filter (· ∈ A)).image
          (fun a => d - a) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, a, ha, rfl⟩
      have h1' : j - (T : ℤ) ≤ d - a := h1
      have h2' : d - a < j := h2
      exact ⟨a, ⟨⟨by omega, by omega⟩, ha⟩, rfl⟩
    · rintro ⟨a, ⟨⟨h1, h2⟩, ha⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, a, ha, rfl⟩
      · show j - (T : ℤ) ≤ d - a
        omega
      · show d - a < j
        omega
  unfold winCount
  rw [hinterval, hset, Finset.card_image_of_injective _ hinj]
/-! ### Bound (1): the first-window variance bound -/

/-- The right-hand low count equals the reflected left-hand low count. -/
lemma card_filter_right_eq (A : Finset ℤ) (T : ℕ) (d : ℤ) (mean α : ℝ) :
    ((Finset.Ico (d + 1) (d + (T : ℤ) + 1)).filter
        (fun i => (winCount A T i : ℝ) < α * mean)).card
      = lowCountL (A.image (fun a => d - a)) T mean α := by
  unfold lowCountL
  apply Finset.card_bij (fun i _ => d + (T : ℤ) + 1 - i)
  · intro i hi
    rw [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [winCount_reflect]
    have hidx : d + (T : ℤ) + 1 - (d + (T : ℤ) + 1 - i) = i := by ring
    rw [hidx]
    exact hi.2
  · intro i _ j _ h
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    refine ⟨d + (T : ℤ) + 1 - j, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [← winCount_reflect]
      exact hj.2
    · omega

/-- A per-term squared-deviation bound, from a one-sided window-count bound
below the mean. -/
lemma sq_sub_ge_of_lt (w mean α : ℝ) (hmean : 0 < mean) (hα : α < 1)
    (hw : w < α * mean) : ((1 - α) * mean) ^ 2 ≤ (w - mean) ^ 2 := by
  have h1 : (0 : ℝ) ≤ (1 - α) * mean := by positivity
  have h2 : (1 - α) * mean ≤ mean - w := by linarith only [hw]
  have h3 : (w - mean) ^ 2 = (mean - w) ^ 2 := by ring
  rw [h3]
  exact pow_le_pow_left₀ h1 h2 2

/-- A per-term squared-deviation bound, from a one-sided window-count bound
above the mean. -/
lemma sq_sub_ge_of_ge (w mean α : ℝ) (hmean : 0 < mean) (hα : 1 < α)
    (hw : α * mean ≤ w) : ((α - 1) * mean) ^ 2 ≤ (w - mean) ^ 2 := by
  have h1 : (0 : ℝ) ≤ (α - 1) * mean := by positivity
  have h2 : (α - 1) * mean ≤ w - mean := by linarith only [hw]
  exact pow_le_pow_left₀ h1 h2 2

/-- Bound (1) of CHO §2, as a variance lower bound: with
`w₁ = (m₁+n₁)/T`, `w₂ = (m₂+n₂)/T`,
`V ≥ (w₁(1−α₁)² + (2−w₂)(α₂−1)²)·T·mean²`. -/
lemma varV_lower_one (A : Finset ℤ) (T : ℕ) (d : ℤ) (mean : ℝ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hT : 0 < T) (hd : 0 ≤ d) (hmean_pos : 0 < mean)
    (hTd : (T : ℤ) ≤ d)
    (hmean : mean = (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ))) :
    (((lowCountL A T mean 0.72720
          + lowCountL (A.image (fun a => d - a)) T mean 0.72720 : ℕ) : ℝ) / T
        * (1 - 0.72720) ^ 2
      + (2 - ((lowCountL A T mean 1.31609
          + lowCountL (A.image (fun a => d - a)) T mean 1.31609 : ℕ) : ℝ) / T)
        * (1.31609 - 1) ^ 2)
      * (T : ℝ) * mean ^ 2
      ≤ varV A T d := by
  set m₁ := lowCountL A T mean 0.72720 with hm₁_def
  set m₂ := lowCountL A T mean 1.31609 with hm₂_def
  set n₁ := lowCountL (A.image (fun a => d - a)) T mean 0.72720 with hn₁_def
  set n₂ := lowCountL (A.image (fun a => d - a)) T mean 1.31609 with hn₂_def
  have hV : varV A T d
      = ∑ i ∈ Finset.Ico (1 : ℤ) (d + (T : ℤ) + 1),
          ((winCount A T i : ℝ) - mean) ^ 2 := by
    rw [hmean]
    rfl
  have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
    rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
    exact Int.toNat_natCast T
  have hTR' : (d + (T : ℤ) + 1 - (d + 1)).toNat = T := by
    rw [show d + (T : ℤ) + 1 - (d + 1) = (T : ℤ) by ring]
    exact Int.toNat_natCast T
  -- the four filter sets and their cards
  set sL1 := (Finset.Ico (1 : ℤ) ((T : ℤ) + 1)).filter
    (fun i => (winCount A T i : ℝ) < 0.72720 * mean) with hsL1_def
  set sL2 := (Finset.Ico (1 : ℤ) ((T : ℤ) + 1)).filter
    (fun i => 1.31609 * mean ≤ (winCount A T i : ℝ)) with hsL2_def
  set sR1 := (Finset.Ico (d + 1) (d + (T : ℤ) + 1)).filter
    (fun i => (winCount A T i : ℝ) < 0.72720 * mean) with hsR1_def
  set sR2 := (Finset.Ico (d + 1) (d + (T : ℤ) + 1)).filter
    (fun i => 1.31609 * mean ≤ (winCount A T i : ℝ)) with hsR2_def
  have hcL1 : sL1.card = m₁ := rfl
  have hcR1 : sR1.card = n₁ := card_filter_right_eq A T d mean 0.72720
  have hm₂T : m₂ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico, hT'] at h
    exact h
  have hn₂T : n₂ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount (A.image (fun a => d - a)) T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico, hT'] at h
    exact h
  have hcL2 : sL2.card = T - m₂ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico, hT'] at h
    have hneg : (Finset.Ico (1 : ℤ) ((T : ℤ) + 1)).filter
        (fun i => ¬ (winCount A T i : ℝ) < 1.31609 * mean) = sL2 := by
      apply Finset.filter_congr
      intro i _
      simp only [not_lt]
    rw [hneg] at h
    have hf : ((Finset.Ico (1 : ℤ) ((T : ℤ) + 1)).filter
        (fun i => (winCount A T i : ℝ) < 1.31609 * mean)).card = m₂ := rfl
    rw [hf] at h
    omega
  have hcR2 : sR2.card = T - n₂ := by
    have h := Finset.card_filter_add_card_filter_not
      (s := Finset.Ico (d + 1) (d + (T : ℤ) + 1))
      (fun i => (winCount A T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico, hTR'] at h
    have hneg : (Finset.Ico (d + 1) (d + (T : ℤ) + 1)).filter
        (fun i => ¬ (winCount A T i : ℝ) < 1.31609 * mean) = sR2 := by
      apply Finset.filter_congr
      intro i _
      simp only [not_lt]
    rw [hneg] at h
    have hcardR := card_filter_right_eq A T d mean 1.31609
    omega
  -- per-term bounds
  have htermL1 : ∀ i ∈ sL1,
      ((1 - 0.72720) * mean) ^ 2 ≤ ((winCount A T i : ℝ) - mean) ^ 2 := by
    intro i hi
    rw [hsL1_def, Finset.mem_filter] at hi
    exact sq_sub_ge_of_lt _ _ _ hmean_pos (by norm_num) hi.2
  have htermL2 : ∀ i ∈ sL2,
      ((1.31609 - 1) * mean) ^ 2 ≤ ((winCount A T i : ℝ) - mean) ^ 2 := by
    intro i hi
    rw [hsL2_def, Finset.mem_filter] at hi
    exact sq_sub_ge_of_ge _ _ _ hmean_pos (by norm_num) hi.2
  have htermR1 : ∀ i ∈ sR1,
      ((1 - 0.72720) * mean) ^ 2 ≤ ((winCount A T i : ℝ) - mean) ^ 2 := by
    intro i hi
    rw [hsR1_def, Finset.mem_filter] at hi
    exact sq_sub_ge_of_lt _ _ _ hmean_pos (by norm_num) hi.2
  have htermR2 : ∀ i ∈ sR2,
      ((1.31609 - 1) * mean) ^ 2 ≤ ((winCount A T i : ℝ) - mean) ^ 2 := by
    intro i hi
    rw [hsR2_def, Finset.mem_filter] at hi
    exact sq_sub_ge_of_ge _ _ _ hmean_pos (by norm_num) hi.2
  -- sum bounds over the four sets
  have hsumL1 : (m₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
      ≤ ∑ i ∈ sL1, ((winCount A T i : ℝ) - mean) ^ 2 := by
    have h := Finset.sum_le_sum htermL1
    rw [Finset.sum_const, nsmul_eq_mul, hcL1] at h
    exact h
  have hsumL2 : ((T : ℝ) - (m₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
      ≤ ∑ i ∈ sL2, ((winCount A T i : ℝ) - mean) ^ 2 := by
    have h := Finset.sum_le_sum htermL2
    rw [Finset.sum_const, nsmul_eq_mul, hcL2, Nat.cast_sub hm₂T] at h
    exact h
  have hsumR1 : (n₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
      ≤ ∑ i ∈ sR1, ((winCount A T i : ℝ) - mean) ^ 2 := by
    have h := Finset.sum_le_sum htermR1
    rw [Finset.sum_const, nsmul_eq_mul, hcR1] at h
    exact h
  have hsumR2 : ((T : ℝ) - (n₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
      ≤ ∑ i ∈ sR2, ((winCount A T i : ℝ) - mean) ^ 2 := by
    have h := Finset.sum_le_sum htermR2
    rw [Finset.sum_const, nsmul_eq_mul, hcR2, Nat.cast_sub hn₂T] at h
    exact h
  -- the whole sum dominates the left + right sums
  have hsplit : ∑ i ∈ Finset.Ico (1 : ℤ) (d + (T : ℤ) + 1),
        ((winCount A T i : ℝ) - mean) ^ 2
      ≥ (∑ i ∈ Finset.Ico (1 : ℤ) ((T : ℤ) + 1),
          ((winCount A T i : ℝ) - mean) ^ 2)
        + (∑ i ∈ Finset.Ico (d + 1) (d + (T : ℤ) + 1),
            ((winCount A T i : ℝ) - mean) ^ 2) := by
    have h1 : Finset.Ico (1 : ℤ) (d + (T : ℤ) + 1)
        = Finset.Ico (1 : ℤ) ((T : ℤ) + 1)
          ∪ Finset.Ico ((T : ℤ) + 1) (d + (T : ℤ) + 1) := by
      exact (Finset.Ico_union_Ico_eq_Ico (show (1 : ℤ) ≤ (T : ℤ) + 1 by omega)
        (show (T : ℤ) + 1 ≤ d + (T : ℤ) + 1 by omega)).symm
    rw [h1, Finset.sum_union]
    · have h2 : ∑ i ∈ Finset.Ico (d + 1) (d + (T : ℤ) + 1),
            ((winCount A T i : ℝ) - mean) ^ 2
          ≤ ∑ i ∈ Finset.Ico ((T : ℤ) + 1) (d + (T : ℤ) + 1),
              ((winCount A T i : ℝ) - mean) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro x hx
          rw [Finset.mem_Ico] at hx ⊢
          exact ⟨by omega, hx.2⟩
        · intro x _ _
          exact sq_nonneg _
      linarith only [h2]
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Ico] at hx1 hx2
      omega
  -- left and right sums dominate the four filter sums
  have hleft : (m₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
        + ((T : ℝ) - (m₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
      ≤ ∑ i ∈ Finset.Ico (1 : ℤ) ((T : ℤ) + 1),
          ((winCount A T i : ℝ) - mean) ^ 2 := by
    have hunion : sL1 ∪ sL2 ⊆ Finset.Ico (1 : ℤ) ((T : ℤ) + 1) :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj : Disjoint sL1 sL2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [hsL1_def, Finset.mem_filter] at hx1
      rw [hsL2_def, Finset.mem_filter] at hx2
      nlinarith only [hx1.2, hx2.2, hmean_pos]
    calc (m₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
          + ((T : ℝ) - (m₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
        ≤ ∑ i ∈ sL1, ((winCount A T i : ℝ) - mean) ^ 2
          + ∑ i ∈ sL2, ((winCount A T i : ℝ) - mean) ^ 2 :=
          add_le_add hsumL1 hsumL2
      _ = ∑ i ∈ sL1 ∪ sL2, ((winCount A T i : ℝ) - mean) ^ 2 :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ i ∈ Finset.Ico (1 : ℤ) ((T : ℤ) + 1),
            ((winCount A T i : ℝ) - mean) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion (fun i _ _ => sq_nonneg _)
  have hright : (n₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
        + ((T : ℝ) - (n₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
      ≤ ∑ i ∈ Finset.Ico (d + 1) (d + (T : ℤ) + 1),
          ((winCount A T i : ℝ) - mean) ^ 2 := by
    have hunion : sR1 ∪ sR2 ⊆ Finset.Ico (d + 1) (d + (T : ℤ) + 1) :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hdisj : Disjoint sR1 sR2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [hsR1_def, Finset.mem_filter] at hx1
      rw [hsR2_def, Finset.mem_filter] at hx2
      nlinarith only [hx1.2, hx2.2, hmean_pos]
    calc (n₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
          + ((T : ℝ) - (n₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2
        ≤ ∑ i ∈ sR1, ((winCount A T i : ℝ) - mean) ^ 2
          + ∑ i ∈ sR2, ((winCount A T i : ℝ) - mean) ^ 2 :=
          add_le_add hsumR1 hsumR2
      _ = ∑ i ∈ sR1 ∪ sR2, ((winCount A T i : ℝ) - mean) ^ 2 :=
          (Finset.sum_union hdisj).symm
      _ ≤ ∑ i ∈ Finset.Ico (d + 1) (d + (T : ℤ) + 1),
            ((winCount A T i : ℝ) - mean) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hunion (fun i _ _ => sq_nonneg _)
  -- final algebra: collect the counts into `w₁`, `w₂`
  have hTne : ((T : ℝ)) ≠ 0 := by
    exact_mod_cast hT.ne'
  have halg : ((((m₁ + n₁ : ℕ) : ℝ) / T * (1 - 0.72720) ^ 2
      + (2 - ((m₂ + n₂ : ℕ) : ℝ) / T) * (1.31609 - 1) ^ 2)
      * (T : ℝ) * mean ^ 2)
      = ((m₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
          + ((T : ℝ) - (m₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2)
        + ((n₁ : ℝ) * ((1 - 0.72720) * mean) ^ 2
          + ((T : ℝ) - (n₂ : ℝ)) * ((1.31609 - 1) * mean) ^ 2) := by
    push_cast
    field_simp
    ring
  rw [halg, hV]
  linarith only [hsplit, hleft, hright]
/-! ### Bound (2): the second-window variance bound -/

/-- One-step bound on window counts. -/
lemma winCount_step_le (A : Finset ℤ) (T : ℕ) (hT : 0 < T) (i : ℤ) :
    (winCount A T (i + 1) : ℤ) ≤ (winCount A T i : ℤ) + 1 := by
  have h := winCount_succ A T hT i
  by_cases h1 : i ∈ A <;> by_cases h2 : i - (T : ℤ) ∈ A <;>
    simp [h1, h2] at h ⊢ <;> omega

/-- The prefix count equals the window count when the window starts at or
before `0`. -/
lemma winCount_eq_prefCount (A : Finset ℤ) (T : ℕ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (z : ℤ) (hzT : z ≤ (T : ℤ)) :
    (A.filter (· < z)).card = winCount A T z := by
  unfold winCount
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨ha, haz⟩
    exact ⟨⟨by have := hA0 a ha; omega, haz⟩, ha⟩
  · rintro ⟨⟨_, h2⟩, ha⟩
    exact ⟨ha, h2⟩

/-- Density of a middle interval: the number of points of `A` in `[x, y)` is
at most `(α₂−α₁)·mean + 1` when the window count has crossed `α₁·mean` at `x`
but not yet `α₂·mean` at `y−1`. -/
lemma interval_count_le (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (mean : ℝ) (α₁ α₂ : ℝ)
    (x y : ℤ) (hx1 : 1 ≤ x) (hxy : x ≤ y) (hyT : y ≤ (T : ℤ))
    (hlo : α₁ * mean ≤ (winCount A T x : ℝ))
    (hhi : (winCount A T (y - 1) : ℝ) < α₂ * mean) :
    ((A.filter (fun a => x ≤ a ∧ a < y)).card : ℝ) ≤ (α₂ - α₁) * mean + 1 := by
  have hprefx := winCount_eq_prefCount A T hA0 x (by omega)
  have hprefy := winCount_eq_prefCount A T hA0 y hyT
  have hsplit : (A.filter (· < y)).card
      = (A.filter (· < x)).card + (A.filter (fun a => x ≤ a ∧ a < y)).card := by
    have hset : A.filter (· < y)
        = A.filter (· < x) ∪ A.filter (fun a => x ≤ a ∧ a < y) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨ha, hay⟩
        by_cases hax : a < x
        · exact Or.inl ⟨ha, hax⟩
        · exact Or.inr ⟨ha, by omega, hay⟩
      · rintro (⟨ha, hax⟩ | ⟨ha, hax, hay⟩)
        · exact ⟨ha, by omega⟩
        · exact ⟨ha, hay⟩
    rw [hset, Finset.card_union_of_disjoint]
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rw [Finset.mem_filter] at ha1 ha2
    omega
  have hle : (A.filter (· < x)).card ≤ (A.filter (· < y)).card := by
    apply Finset.card_le_card
    intro a ha
    rw [Finset.mem_filter] at ha ⊢
    exact ⟨ha.1, by omega⟩
  have hleN : winCount A T x ≤ winCount A T y := by
    rw [← hprefx, ← hprefy]; exact hle
  have hnat : (A.filter (fun a => x ≤ a ∧ a < y)).card
      = (A.filter (· < y)).card - (A.filter (· < x)).card := by omega
  have hcard : ((A.filter (fun a => x ≤ a ∧ a < y)).card : ℝ)
      = (winCount A T y : ℝ) - (winCount A T x : ℝ) := by
    rw [hnat, hprefy, hprefx, Nat.cast_sub hleN]
  rw [hcard]
  have hstepR : (winCount A T y : ℝ) ≤ (winCount A T (y - 1) : ℝ) + 1 := by
    have h1 : y - 1 + 1 = y := by omega
    have h2 := winCount_step_le A T hT (y - 1)
    rw [h1] at h2
    exact_mod_cast h2
  linarith only [hlo, hhi, hstepR]

/-- Density of a middle interval, allowing the right endpoint `y = T + 1`:
the number of points of `A` in `[x, y)` is at most `(α₂−α₁)·mean + 1` when
the window count has crossed `α₁·mean` at `x` but not yet `α₂·mean` at
`y−1`. The `y = T + 1` case (needed when the upper cutoff equals `T`)
is handled by splitting off the single point `T`. -/
lemma interval_count_le_succ (A : Finset ℤ) (T : ℕ) (hT : 0 < T)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (mean : ℝ) (α₁ α₂ : ℝ)
    (x y : ℤ) (hx1 : 1 ≤ x) (hxy : x ≤ y) (hxT : x ≤ (T : ℤ))
    (hyT : y ≤ (T : ℤ) + 1)
    (hlo : α₁ * mean ≤ (winCount A T x : ℝ))
    (hhi : (winCount A T (y - 1) : ℝ) < α₂ * mean) :
    ((A.filter (fun a => x ≤ a ∧ a < y)).card : ℝ) ≤ (α₂ - α₁) * mean + 1 := by
  rcases lt_or_ge y ((T : ℤ) + 1) with hy | hy
  · exact interval_count_le A T hT hA0 mean α₁ α₂ x y hx1 hxy (by omega) hlo hhi
  · have hyT1 : y = (T : ℤ) + 1 := by omega
    subst hyT1
    have hhiT : (winCount A T (T : ℤ) : ℝ) < α₂ * mean := by
      have e : ((T : ℤ) + 1) - 1 = (T : ℤ) := by ring
      rw [e] at hhi
      exact hhi
    have hsplit : (A.filter (· < (T : ℤ))).card
        = (A.filter (· < x)).card + (A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card := by
      have hset : A.filter (· < (T : ℤ))
          = A.filter (· < x) ∪ A.filter (fun a => x ≤ a ∧ a < (T : ℤ)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hay⟩
          by_cases hax : a < x
          · exact Or.inl ⟨ha, hax⟩
          · exact Or.inr ⟨ha, by omega, hay⟩
        · rintro (⟨ha, hax⟩ | ⟨ha, hax, hay⟩)
          · exact ⟨ha, by omega⟩
          · exact ⟨ha, hay⟩
      rw [hset, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      rw [Finset.mem_filter] at ha1 ha2
      omega
    have hle : (A.filter (· < x)).card ≤ (A.filter (· < (T : ℤ))).card := by
      apply Finset.card_le_card
      intro a ha
      rw [Finset.mem_filter] at ha ⊢
      exact ⟨ha.1, by omega⟩
    have hprefT := winCount_eq_prefCount A T hA0 (T : ℤ) le_rfl
    have hprefx := winCount_eq_prefCount A T hA0 x hxT
    have hcard : ((A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card : ℝ)
        = (winCount A T (T : ℤ) : ℝ) - (winCount A T x : ℝ) := by
      have hnat : (A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card
          = (A.filter (· < (T : ℤ))).card - (A.filter (· < x)).card := by omega
      rw [hnat, Nat.cast_sub hle, hprefT, hprefx]
    have hmid : ((A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card : ℝ)
        ≤ (α₂ - α₁) * mean := by
      rw [hcard]
      linarith only [hhiT, hlo]
    have hlast : ((A.filter (fun a => x ≤ a ∧ a < (T : ℤ) + 1)).card : ℝ)
        ≤ ((A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card : ℝ) + 1 := by
      have hset : A.filter (fun a => x ≤ a ∧ a < (T : ℤ) + 1)
          = A.filter (fun a => x ≤ a ∧ a < (T : ℤ))
            ∪ (A.filter (fun a => a = (T : ℤ))) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨ha, hax, hay⟩
          by_cases h : a = (T : ℤ)
          · exact Or.inr ⟨ha, h⟩
          · exact Or.inl ⟨ha, hax, by omega⟩
        · rintro (⟨ha, hax, hay⟩ | ⟨ha, h⟩)
          · exact ⟨ha, hax, by omega⟩
          · exact ⟨ha, by omega, by omega⟩
      have hdisj : Disjoint (A.filter (fun a => x ≤ a ∧ a < (T : ℤ)))
          (A.filter (fun a => a = (T : ℤ))) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        rw [Finset.mem_filter] at ha1 ha2
        omega
      have hone : (A.filter (fun a => a = (T : ℤ))).card ≤ 1 := by
        have hsub : A.filter (fun a => a = (T : ℤ)) ⊆ {(T : ℤ)} := by
          intro a ha
          rw [Finset.mem_filter] at ha
          rw [Finset.mem_singleton]
          exact ha.2
        exact le_trans (Finset.card_le_card hsub) (by simp)
      have hcard2 : (A.filter (fun a => x ≤ a ∧ a < (T : ℤ) + 1)).card
          = (A.filter (fun a => x ≤ a ∧ a < (T : ℤ))).card
            + (A.filter (fun a => a = (T : ℤ))).card := by
        rw [hset, Finset.card_union_of_disjoint hdisj]
      have hone' : ((A.filter (fun a => a = (T : ℤ))).card : ℝ) ≤ 1 := by
        exact_mod_cast hone
      rw [hcard2]
      push_cast
      linarith only [hone']
    linarith only [hmid, hlast]

/-- Squared-deviation bound from a one-sided gap: if `x ≥ a − E` with
`a, E ≥ 0`, then `x² ≥ a² − 2Ea`. -/
lemma sq_ge_of_ge_sub (x a E : ℝ) (ha : 0 ≤ a) (hE : 0 ≤ E) (hx : a - E ≤ x) :
    a ^ 2 - 2 * E * a ≤ x ^ 2 := by
  rcases le_total a (2 * E) with h | h
  · have h0 : a ^ 2 - 2 * E * a ≤ 0 := by nlinarith only [ha, hE, h]
    exact le_trans h0 (sq_nonneg x)
  · have hx0 : 0 ≤ a - E := by linarith only [h, hE]
    have h2 := pow_le_pow_left₀ hx0 hx 2
    nlinarith only [h2, hE]

/-- The cast of an integer `toNat` is the positive part. -/
lemma int_toNat_cast_max (z : ℤ) : ((z.toNat : ℝ)) = max (z : ℝ) 0 := by
  rcases le_total 0 z with h | h
  · have h1 : ((z.toNat : ℕ) : ℝ) = (z : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
    rw [h1]
    exact le_antisymm (le_max_left _ _) (max_le le_rfl (by exact_mod_cast h))
  · have h1 : ((z.toNat : ℕ) : ℝ) = (0 : ℝ) := by
      simp [Int.toNat_of_nonpos h]
    rw [h1]
    exact le_antisymm (le_max_right _ _) (max_le (by exact_mod_cast h) le_rfl)

/-- Bound (2) of CHO §2, as a variance lower bound for the second window:
with `δ₁ = c − α₁ = 0.14118`, `δ₂ = c − (α₂−α₁) = 0.27949`,
`V(T′) ≥ [(m₂−m₁−T′)₊ + (n₂−n₁−T′)₊]·(δ₂²τ²u² − 4u)
  + (m₁+n₁)·(δ₁²τ²u² − 2u)`. -/
lemma varV_lower_two (A : Finset ℤ) (T T' : ℕ) (d : ℤ) (mean mean' u : ℝ)
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (hT : 0 < T) (hT' : 0 < T') (hT'T : T' < T) (hd : 0 ≤ d)
    (hmean_pos : 0 < mean) (hmean'_pos : 0 < mean')
    (hTd : (T : ℤ) ≤ d) (hTd2 : 2 * (T : ℤ) + 2 ≤ d + (T' : ℤ))
    (hmean : mean = (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)))
    (hmean' : mean' = (A.card : ℝ) * (T' : ℝ) / ((T' : ℝ) + (d : ℝ)))
    (hu : 4 ≤ u)
    (hmean_ub : mean ≤ (1.07950 : ℝ) * u + 4)
    (hmean'_lb : (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3 ≤ mean') :
    (max ((lowCountL A T mean 1.31609 : ℝ) - (lowCountL A T mean 0.72720 : ℝ)
          - (T' : ℝ)) 0
      + max ((lowCountL (A.image (fun a => d - a)) T mean 1.31609 : ℝ)
          - (lowCountL (A.image (fun a => d - a)) T mean 0.72720 : ℝ)
          - (T' : ℝ)) 0)
        * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
      + ((lowCountL A T mean 0.72720 : ℝ)
          + (lowCountL (A.image (fun a => d - a)) T mean 0.72720 : ℝ))
        * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
      ≤ varV A T' d := by
  set m₁ := lowCountL A T mean 0.72720 with hm₁_def
  set m₂ := lowCountL A T mean 1.31609 with hm₂_def
  set A' := A.image (fun a => d - a) with hA'_def
  set n₁ := lowCountL A' T mean 0.72720 with hn₁_def
  set n₂ := lowCountL A' T mean 1.31609 with hn₂_def
  have hm₂T : m₂ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico] at h
    have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
      rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
      exact Int.toNat_natCast T
    rw [hT'] at h
    rw [hm₂_def]
    exact h
  have hn₂T : n₂ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A' T i : ℝ) < 1.31609 * mean)
    rw [Int.card_Ico] at h
    have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
      rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
      exact Int.toNat_natCast T
    rw [hT'] at h
    rw [hn₂_def]
    exact h
  have hm₁T : m₁ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A T i : ℝ) < 0.72720 * mean)
    rw [Int.card_Ico] at h
    have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
      rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
      exact Int.toNat_natCast T
    rw [hT'] at h
    rw [hm₁_def]
    exact h
  have hn₁T : n₁ ≤ T := by
    have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
      (fun i => (winCount A' T i : ℝ) < 0.72720 * mean)
    rw [Int.card_Ico] at h
    have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
      rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
      exact Int.toNat_natCast T
    rw [hT'] at h
    rw [hn₁_def]
    exact h
  have hA'0 : ∀ a ∈ A', 0 ≤ a := by
    intro a ha
    rw [hA'_def, Finset.mem_image] at ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    have := hAd a₀ ha₀
    omega
  have hV : varV A T' d
      = ∑ i ∈ Finset.Ico (1 : ℤ) (d + (T' : ℤ) + 1),
          ((winCount A T' i : ℝ) - mean') ^ 2 := by
    rw [hmean']
    rfl
  -- the four ranges (left low / left middle / right low / right middle)
  set sLlow := Finset.Ico (1 : ℤ) ((m₁ : ℤ) + 1) with hsLlow_def
  set sLmid := Finset.Ico ((m₁ : ℤ) + (T' : ℤ) + 2) ((m₂ : ℤ) + 2) with hsLmid_def
  set sRlow := Finset.Ico ((d : ℤ) + (T' : ℤ) + 1 - (n₁ : ℤ))
    ((d : ℤ) + (T' : ℤ) + 1) with hsRlow_def
  set sRmid := Finset.Ico ((d : ℤ) + (T' : ℤ) - (n₂ : ℤ))
    ((d : ℤ) - (n₁ : ℤ)) with hsRmid_def
  -- cutoff facts, derived from membership in the middle ranges
  have hcutL1 : ∀ i ∈ sLmid, (0.72720 : ℝ) * mean ≤ (winCount A T ((m₁ : ℤ) + 1) : ℝ) := by
    intro i hi
    rw [hsLmid_def, Finset.mem_Ico] at hi
    have hm₁T : (m₁ : ℤ) < (T : ℤ) := by omega
    have h1 : ((m₁ : ℤ) + 1 : ℤ) ≤ (T : ℤ) := by omega
    have h2 : (lowCountL A T mean 0.72720 : ℤ) < (m₁ : ℤ) + 1 := by omega
    exact winCount_ge_of_gt_lowCountL A T hT hA0 mean 0.72720 h1 h2
  have hcutL2 : ∀ i ∈ sLmid, (winCount A T (m₂ : ℤ) : ℝ) < (1.31609 : ℝ) * mean := by
    intro i hi
    rw [hsLmid_def, Finset.mem_Ico] at hi
    have hm₂1 : 1 ≤ (m₂ : ℤ) := by omega
    have h1 : (m₂ : ℤ) ≤ (lowCountL A T mean 1.31609 : ℤ) := by omega
    exact winCount_lt_of_le_lowCountL A T hT hA0 mean 1.31609 hm₂1 h1
  have hcutR1 : ∀ i ∈ sRmid, (0.72720 : ℝ) * mean
      ≤ (winCount A' T ((n₁ : ℤ) + 1) : ℝ) := by
    intro i hi
    rw [hsRmid_def, Finset.mem_Ico] at hi
    have hn₁T : (n₁ : ℤ) < (T : ℤ) := by omega
    have h1 : ((n₁ : ℤ) + 1 : ℤ) ≤ (T : ℤ) := by omega
    have h2 : (lowCountL A' T mean 0.72720 : ℤ) < (n₁ : ℤ) + 1 := by omega
    exact winCount_ge_of_gt_lowCountL A' T hT hA'0 mean 0.72720 h1 h2
  have hcutR2 : ∀ i ∈ sRmid, (winCount A' T (n₂ : ℤ) : ℝ) < (1.31609 : ℝ) * mean := by
    intro i hi
    rw [hsRmid_def, Finset.mem_Ico] at hi
    have hn₂1 : 1 ≤ (n₂ : ℤ) := by omega
    have h1 : (n₂ : ℤ) ≤ (lowCountL A' T mean 1.31609 : ℤ) := by omega
    exact winCount_lt_of_le_lowCountL A' T hT hA'0 mean 1.31609 hn₂1 h1
  -- per-term bounds
  have htermLlow : ∀ i ∈ sLlow,
      ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
        ≤ ((winCount A T' i : ℝ) - mean') ^ 2 := by
    intro i hi
    rw [hsLlow_def, Finset.mem_Ico] at hi
    have hlt : (winCount A T i : ℝ) < (0.72720 : ℝ) * mean := by
      apply winCount_lt_of_le_lowCountL A T hT hA0 mean 0.72720 (by omega : (1:ℤ) ≤ i)
      omega
    have hle : (winCount A T' i : ℝ) ≤ (winCount A T i : ℝ) := by
      exact_mod_cast winCount_mono_window A T T' (by omega) i
    have hgap : (0.14118 : ℝ) * ((1.07950 : ℝ) * u) - 5.9088 ≤ mean' - (winCount A T' i : ℝ) := by
      have h1 : (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3 - (0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4)
          = (0.14118 : ℝ) * ((1.07950 : ℝ) * u) - 5.9088 := by ring
      have h2 : mean' - (winCount A T' i : ℝ)
          ≥ (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3 - (0.72720 : ℝ) * mean := by linarith only [hmean'_lb, hlt, hle]
      have h3 : (0.72720 : ℝ) * mean ≤ (0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) := by
        apply mul_le_mul_of_nonneg_left hmean_ub (by norm_num)
      linarith only [h1, h2, h3]
    have hsq := sq_ge_of_ge_sub (mean' - (winCount A T' i : ℝ))
      ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) 5.9088
      (by positivity) (by norm_num) hgap
    have hnum : 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) ≤ 2 * u := by
      have h4 : 2 * 5.9088 * (0.14118 : ℝ) * (1.07950 : ℝ) ≤ 2 := by norm_num
      nlinarith only [h4, hu]
    have hsq2 : ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) ^ 2
        - 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u))
        = (0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2
          - 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) := by ring
    rw [hsq2] at hsq
    have hsq3 : ((winCount A T' i : ℝ) - mean') ^ 2
        = (mean' - (winCount A T' i : ℝ)) ^ 2 := by ring
    rw [hsq3]
    linarith only [hsq, hnum]
  have htermLmid : ∀ i ∈ sLmid,
      ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
        ≤ ((winCount A T' i : ℝ) - mean') ^ 2 := by
    intro i hi
    rw [hsLmid_def, Finset.mem_Ico] at hi
    have hlo := hcutL1 i (by rw [hsLmid_def, Finset.mem_Ico]; exact hi)
    have hhi := hcutL2 i (by rw [hsLmid_def, Finset.mem_Ico]; exact hi)
    have hhi' : (winCount A T (((m₂ : ℤ) + 1) - 1) : ℝ) < (1.31609 : ℝ) * mean := by
      have hidx : ((m₂ : ℤ) + 1) - 1 = (m₂ : ℤ) := by ring
      rw [hidx]
      exact hhi
    have hdens := interval_count_le_succ A T hT hA0 mean 0.72720 1.31609
      ((m₁ : ℤ) + 1) ((m₂ : ℤ) + 1) (by omega) (by omega) (by omega) (by omega) hlo hhi'
    have hwin : (winCount A T' i : ℝ)
        ≤ (A.filter (fun a => (m₁ : ℤ) + 1 ≤ a ∧ a < (m₂ : ℤ) + 1)).card := by
      have hsub : (Finset.Ico (i - (T' : ℤ)) i).filter (· ∈ A)
          ⊆ A.filter (fun a => (m₁ : ℤ) + 1 ≤ a ∧ a < (m₂ : ℤ) + 1) := by
        intro a ha
        rw [Finset.mem_filter, Finset.mem_Ico] at ha
        rw [Finset.mem_filter]
        exact ⟨ha.2, by omega, by omega⟩
      have h := Finset.card_le_card hsub
      have e : winCount A T' i
          = ((Finset.Ico (i - (T' : ℤ)) i).filter (· ∈ A)).card := rfl
      rw [e]
      exact_mod_cast h
    have hgap : (0.27949 : ℝ) * ((1.07950 : ℝ) * u) - 6.35556
        ≤ mean' - (winCount A T' i : ℝ) := by
      have h1 : (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3
          - ((1.31609 - 0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) + 1)
          = (0.27949 : ℝ) * ((1.07950 : ℝ) * u) - 6.35556 := by ring
      have h2 : mean' - (winCount A T' i : ℝ)
          ≥ (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3
            - ((1.31609 - 0.72720 : ℝ) * mean + 1) := by linarith only [hmean'_lb, hdens, hwin]
      have h3 : (1.31609 - 0.72720 : ℝ) * mean
          ≤ (1.31609 - 0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) := by
        apply mul_le_mul_of_nonneg_left hmean_ub (by norm_num)
      linarith only [h1, h2, h3]
    have hsq := sq_ge_of_ge_sub (mean' - (winCount A T' i : ℝ))
      ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) 6.35556
      (by positivity) (by norm_num) hgap
    have hnum : 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) ≤ 4 * u := by
      have h4 : 2 * 6.35556 * (0.27949 : ℝ) * (1.07950 : ℝ) ≤ 4 := by norm_num
      nlinarith only [h4, hu]
    have hsq2 : ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) ^ 2
        - 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u))
        = (0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2
          - 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) := by ring
    rw [hsq2] at hsq
    have hsq3 : ((winCount A T' i : ℝ) - mean') ^ 2
        = (mean' - (winCount A T' i : ℝ)) ^ 2 := by ring
    rw [hsq3]
    linarith only [hsq, hnum]
  have htermRlow : ∀ i ∈ sRlow,
      ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
        ≤ ((winCount A T' i : ℝ) - mean') ^ 2 := by
    intro i hi
    rw [hsRlow_def, Finset.mem_Ico] at hi
    set j := (d : ℤ) + (T' : ℤ) + 1 - i with hj_def
    have hj1 : (1 : ℤ) ≤ j := by omega
    have hj2 : j ≤ (n₁ : ℤ) := by omega
    have hlt : (winCount A' T j : ℝ) < (0.72720 : ℝ) * mean := by
      apply winCount_lt_of_le_lowCountL A' T hT hA'0 mean 0.72720 hj1
      omega
    have hle : (winCount A' T' j : ℝ) ≤ (winCount A' T j : ℝ) := by
      exact_mod_cast winCount_mono_window A' T T' (by omega) j
    have hrefl : winCount A T' i = winCount A' T' j := by
      have h := winCount_reflect A T' d j
      rw [hj_def] at h
      have hidx : d + (T' : ℤ) + 1 - ((d : ℤ) + (T' : ℤ) + 1 - i) = i := by ring
      rw [hidx] at h
      exact h.symm
    have hgap : (0.14118 : ℝ) * ((1.07950 : ℝ) * u) - 5.9088 ≤ mean' - (winCount A T' i : ℝ) := by
      have h1 : (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3 - (0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4)
          = (0.14118 : ℝ) * ((1.07950 : ℝ) * u) - 5.9088 := by ring
      have h2 : mean' - (winCount A T' i : ℝ)
          ≥ (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3 - (0.72720 : ℝ) * mean := by
        rw [hrefl]; linarith only [hmean'_lb, hlt, hle]
      have h3 : (0.72720 : ℝ) * mean ≤ (0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) := by
        apply mul_le_mul_of_nonneg_left hmean_ub (by norm_num)
      linarith only [h1, h2, h3]
    have hsq := sq_ge_of_ge_sub (mean' - (winCount A T' i : ℝ))
      ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) 5.9088
      (by positivity) (by norm_num) hgap
    have hnum : 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) ≤ 2 * u := by
      have h4 : 2 * 5.9088 * (0.14118 : ℝ) * (1.07950 : ℝ) ≤ 2 := by norm_num
      nlinarith only [h4, hu]
    have hsq2 : ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) ^ 2
        - 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u))
        = (0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2
          - 2 * 5.9088 * ((0.14118 : ℝ) * ((1.07950 : ℝ) * u)) := by ring
    rw [hsq2] at hsq
    have hsq3 : ((winCount A T' i : ℝ) - mean') ^ 2
        = (mean' - (winCount A T' i : ℝ)) ^ 2 := by ring
    rw [hsq3]
    linarith only [hsq, hnum]
  have htermRmid : ∀ i ∈ sRmid,
      ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
        ≤ ((winCount A T' i : ℝ) - mean') ^ 2 := by
    intro i hi
    rw [hsRmid_def, Finset.mem_Ico] at hi
    have hlo := hcutR1 i (by rw [hsRmid_def, Finset.mem_Ico]; exact hi)
    have hhi := hcutR2 i (by rw [hsRmid_def, Finset.mem_Ico]; exact hi)
    have hhi' : (winCount A' T (((n₂ : ℤ) + 1) - 1) : ℝ) < (1.31609 : ℝ) * mean := by
      have hidx : ((n₂ : ℤ) + 1) - 1 = (n₂ : ℤ) := by ring
      rw [hidx]
      exact hhi
    have hdens := interval_count_le_succ A' T hT hA'0 mean 0.72720 1.31609
      ((n₁ : ℤ) + 1) ((n₂ : ℤ) + 1) (by omega) (by omega) (by omega) (by omega) hlo hhi'
    set j := (d : ℤ) + (T' : ℤ) + 1 - i with hj_def
    have hrefl : winCount A T' i = winCount A' T' j := by
      have h := winCount_reflect A T' d j
      rw [hj_def] at h
      have hidx : d + (T' : ℤ) + 1 - ((d : ℤ) + (T' : ℤ) + 1 - i) = i := by ring
      rw [hidx] at h
      exact h.symm
    have hwin : (winCount A' T' j : ℝ)
        ≤ (A'.filter (fun a => (n₁ : ℤ) + 1 ≤ a ∧ a < (n₂ : ℤ) + 1)).card := by
      have hsub : (Finset.Ico (j - (T' : ℤ)) j).filter (· ∈ A')
          ⊆ A'.filter (fun a => (n₁ : ℤ) + 1 ≤ a ∧ a < (n₂ : ℤ) + 1) := by
        intro a ha
        rw [Finset.mem_filter, Finset.mem_Ico] at ha
        rw [Finset.mem_filter]
        exact ⟨ha.2, by omega, by omega⟩
      have h := Finset.card_le_card hsub
      have e : winCount A' T' j
          = ((Finset.Ico (j - (T' : ℤ)) j).filter (· ∈ A')).card := rfl
      rw [e]
      exact_mod_cast h
    have hgap : (0.27949 : ℝ) * ((1.07950 : ℝ) * u) - 6.35556
        ≤ mean' - (winCount A T' i : ℝ) := by
      have h1 : (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3
          - ((1.31609 - 0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) + 1)
          = (0.27949 : ℝ) * ((1.07950 : ℝ) * u) - 6.35556 := by ring
      have h2 : mean' - (winCount A T' i : ℝ)
          ≥ (0.86838 : ℝ) * (1.07950 : ℝ) * u - 3
            - ((1.31609 - 0.72720 : ℝ) * mean + 1) := by
        rw [hrefl]; linarith only [hmean'_lb, hdens, hwin]
      have h3 : (1.31609 - 0.72720 : ℝ) * mean
          ≤ (1.31609 - 0.72720 : ℝ) * ((1.07950 : ℝ) * u + 4) := by
        apply mul_le_mul_of_nonneg_left hmean_ub (by norm_num)
      linarith only [h1, h2, h3]
    have hsq := sq_ge_of_ge_sub (mean' - (winCount A T' i : ℝ))
      ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) 6.35556
      (by positivity) (by norm_num) hgap
    have hnum : 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) ≤ 4 * u := by
      have h4 : 2 * 6.35556 * (0.27949 : ℝ) * (1.07950 : ℝ) ≤ 4 := by norm_num
      nlinarith only [h4, hu]
    have hsq2 : ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) ^ 2
        - 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u))
        = (0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2
          - 2 * 6.35556 * ((0.27949 : ℝ) * ((1.07950 : ℝ) * u)) := by ring
    rw [hsq2] at hsq
    have hsq3 : ((winCount A T' i : ℝ) - mean') ^ 2
        = (mean' - (winCount A T' i : ℝ)) ^ 2 := by ring
    rw [hsq3]
    linarith only [hsq, hnum]
  -- sum bounds over the four ranges
  have hsumLlow : (m₁ : ℝ) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
      ≤ ∑ i ∈ sLlow, ((winCount A T' i : ℝ) - mean') ^ 2 := by
    have h := Finset.sum_le_sum htermLlow
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc : sLlow.card = m₁ := by
      rw [hsLlow_def, Int.card_Ico]
      simp
    rw [hc] at h
    exact h
  have hsumLmid : (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0)
        * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
      ≤ ∑ i ∈ sLmid, ((winCount A T' i : ℝ) - mean') ^ 2 := by
    have h := Finset.sum_le_sum htermLmid
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc : (sLmid.card : ℝ) = max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0 := by
      rw [hsLmid_def, Int.card_Ico, int_toNat_cast_max]
      congr 1
      push_cast
      ring
    rw [hc] at h
    exact h
  have hsumRlow : (n₁ : ℝ) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
      ≤ ∑ i ∈ sRlow, ((winCount A T' i : ℝ) - mean') ^ 2 := by
    have h := Finset.sum_le_sum htermRlow
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc : sRlow.card = n₁ := by
      rw [hsRlow_def, Int.card_Ico]
      have h1 : (d : ℤ) + (T' : ℤ) + 1 - ((d : ℤ) + (T' : ℤ) + 1 - (n₁ : ℤ)) = (n₁ : ℤ) := by ring
      rw [h1]
      exact Int.toNat_natCast n₁
    rw [hc] at h
    exact h
  have hsumRmid : (max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
        * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
      ≤ ∑ i ∈ sRmid, ((winCount A T' i : ℝ) - mean') ^ 2 := by
    have h := Finset.sum_le_sum htermRmid
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hc : (sRmid.card : ℝ) = max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 := by
      rw [hsRmid_def, Int.card_Ico, int_toNat_cast_max]
      congr 1
      push_cast
      ring
    rw [hc] at h
    exact h
  -- the four ranges are disjoint and inside the `V(T′)` range
  have hdisj1 : Disjoint sLlow sLmid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [hsLlow_def, Finset.mem_Ico] at hx1
    rw [hsLmid_def, Finset.mem_Ico] at hx2
    omega
  have hdisj2 : Disjoint (sLlow ∪ sLmid) sRlow := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_union, hsLlow_def, Finset.mem_Ico,
      hsLmid_def, Finset.mem_Ico] at hx1
    rw [hsRlow_def, Finset.mem_Ico] at hx2
    omega
  have hdisj3 : Disjoint (sLlow ∪ sLmid ∪ sRlow) sRmid := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_union, Finset.mem_union,
      hsLlow_def, Finset.mem_Ico, hsLmid_def, Finset.mem_Ico,
      hsRlow_def, Finset.mem_Ico] at hx1
    rw [hsRmid_def, Finset.mem_Ico] at hx2
    omega
  have hsub : sLlow ∪ sLmid ∪ sRlow ∪ sRmid
      ⊆ Finset.Ico (1 : ℤ) (d + (T' : ℤ) + 1) := by
    intro x hx
    rw [Finset.mem_union, Finset.mem_union,
      Finset.mem_union, hsLlow_def, Finset.mem_Ico,
      hsLmid_def, Finset.mem_Ico, hsRlow_def, Finset.mem_Ico,
      hsRmid_def, Finset.mem_Ico] at hx
    rw [Finset.mem_Ico]
    omega
  have hVge : (∑ i ∈ sLlow, ((winCount A T' i : ℝ) - mean') ^ 2)
        + (∑ i ∈ sLmid, ((winCount A T' i : ℝ) - mean') ^ 2)
        + (∑ i ∈ sRlow, ((winCount A T' i : ℝ) - mean') ^ 2)
        + (∑ i ∈ sRmid, ((winCount A T' i : ℝ) - mean') ^ 2)
      ≤ ∑ i ∈ Finset.Ico (1 : ℤ) (d + (T' : ℤ) + 1),
          ((winCount A T' i : ℝ) - mean') ^ 2 := by
    have hsum : (∑ i ∈ sLlow, ((winCount A T' i : ℝ) - mean') ^ 2)
          + (∑ i ∈ sLmid, ((winCount A T' i : ℝ) - mean') ^ 2)
          + (∑ i ∈ sRlow, ((winCount A T' i : ℝ) - mean') ^ 2)
          + (∑ i ∈ sRmid, ((winCount A T' i : ℝ) - mean') ^ 2)
        = ∑ i ∈ sLlow ∪ sLmid ∪ sRlow ∪ sRmid,
            ((winCount A T' i : ℝ) - mean') ^ 2 := by
      rw [Finset.sum_union hdisj3, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    rw [hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => sq_nonneg _)
  rw [hV]
  linarith only [hVge, hsumLlow, hsumLmid, hsumRlow, hsumRmid]
/-! ### Diameter bound: dichotomy + inversion -/

/-- The low count is monotone in the level. -/
lemma lowCountL_mono (A : Finset ℤ) (T : ℕ) (mean : ℝ) (hmean : 0 ≤ mean)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    lowCountL A T mean α₁ ≤ lowCountL A T mean α₂ := by
  unfold lowCountL
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, ?_⟩
  exact lt_of_lt_of_le hi.2 (mul_le_mul_of_nonneg_right hα hmean)

/-- A Sidon set of nonnegative integers stays Sidon under `Int.toNat`. -/
lemma IsSidon_toNat (A : Finset ℤ) (hA0 : ∀ a ∈ A, 0 ≤ a)
    (hSidon : IsSidon (A : Set ℤ)) :
    IsSidon ((A.image (fun a => a.toNat)) : Set ℕ) := by
  intro b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ hsum
  rw [Finset.coe_image, Set.mem_image] at hb₁ hb₂ hb₃ hb₄
  obtain ⟨a₁, ha₁, rfl⟩ := hb₁
  obtain ⟨a₂, ha₂, rfl⟩ := hb₂
  obtain ⟨a₃, ha₃, rfl⟩ := hb₃
  obtain ⟨a₄, ha₄, rfl⟩ := hb₄
  have h1 : (a₁ + a₃).toNat = (a₂ + a₄).toNat := by
    rw [Int.toNat_add (hA0 a₁ ha₁) (hA0 a₃ ha₃),
      Int.toNat_add (hA0 a₂ ha₂) (hA0 a₄ ha₄)]
    exact hsum
  have h2 : a₁ + a₃ = a₂ + a₄ := by
    have hnn1 : 0 ≤ a₁ + a₃ := add_nonneg (hA0 a₁ ha₁) (hA0 a₃ ha₃)
    have hnn2 : 0 ≤ a₂ + a₄ := add_nonneg (hA0 a₂ ha₂) (hA0 a₄ ha₄)
    have h3 := congrArg (fun n : ℕ => (n : ℤ)) h1
    rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at h3
  have h4 := hSidon a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ h2
  rcases h4 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by rw [h], by rw [h']⟩
  · exact Or.inr ⟨by rw [h], by rw [h']⟩

/-- `Int.toNat` preserves the cardinality on a set of nonnegative integers. -/
lemma card_image_toNat (A : Finset ℤ) (hA0 : ∀ a ∈ A, 0 ≤ a) :
    (A.image (fun a => a.toNat)).card = A.card := by
  apply Finset.card_image_of_injOn
  intro a₁ ha₁ a₂ ha₂ h
  have h1 : (a₁.toNat : ℤ) = (a₂.toNat : ℤ) := congrArg _ h
  rwa [Int.toNat_of_nonneg (hA0 a₁ ha₁), Int.toNat_of_nonneg (hA0 a₂ ha₂)] at h1

/-- The maximum of the `toNat` image is the `toNat` of the maximum. -/
lemma image_toNat_max (A : Finset ℤ) (hA0 : ∀ a ∈ A, 0 ≤ a)
    (hAne : A.Nonempty) (d : ℤ) (hd : d ∈ A) (hdmax : ∀ a ∈ A, a ≤ d) :
    (A.image (fun a => a.toNat)).max' (hAne.image _) = d.toNat := by
  apply le_antisymm
  · apply Finset.max'_le
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    have h1 : (a.toNat : ℤ) ≤ (d.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg (hA0 a ha),
        Int.toNat_of_nonneg (le_trans (hA0 d hd) (hdmax d hd))]
      exact hdmax a ha
    exact_mod_cast h1
  · apply Finset.le_max'
    rw [Finset.mem_image]
    exact ⟨d, hd, rfl⟩

/-- The minimum of the `toNat` image is `0` when `0 ∈ A`. -/
lemma image_toNat_min (A : Finset ℤ) (hA0 : ∀ a ∈ A, 0 ≤ a)
    (hAne : A.Nonempty) (h0 : (0 : ℤ) ∈ A) :
    (A.image (fun a => a.toNat)).min' (hAne.image _) = 0 := by
  apply le_antisymm
  · apply Finset.min'_le
    rw [Finset.mem_image]
    exact ⟨0, h0, by simp⟩
  · apply Finset.le_min'
    intro b hb
    rw [Finset.mem_image] at hb
    obtain ⟨a, ha, rfl⟩ := hb
    exact Nat.zero_le _

/-- The dichotomy: for `0 ≤ w₁ ≤ w₂ ≤ 2`, at least one of the two
(exact, unrounded) bounds `B₁`, `B₂` is at most `1.99058`.
Note: the paper's displayed rounded coefficients for `B₂` do not match
Cor 1.2 applied to the `V(T′)` bound; the exact coefficients below do,
and the dichotomy still closes with slack `≈ 8.6·10⁻⁷`. -/
lemma dichotomy_bound (w₁ w₂ : ℝ) (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) (hw₂ : w₂ ≤ 2) :
    min ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
        - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2))
      ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
        - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2)
          * (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2
            + w₁ * (0.14118 : ℝ) ^ 2))
      ≤ (1.99058 : ℝ) := by
  rcases le_total (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 with hM | hM
  · have hmax : max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 = 0 := max_eq_right hM
    rw [hmax]
    by_cases hL : ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
          - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * (0 * (0.27949 : ℝ) ^ 2 + w₁ * (0.14118 : ℝ) ^ 2))
        - ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2)) ≥ 0
    · rw [min_eq_left (by linarith only [hL])]
      linarith only [hL, hw₁, hw, hw₂, hM]
    · push_neg at hL
      rw [min_eq_right (by linarith only [hL])]
      linarith only [hL, hw₁, hw, hw₂, hM]
  · have hmax : max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 = w₂ - w₁ - 2 * (0.86838 : ℝ) :=
      max_eq_left hM
    rw [hmax]
    by_cases hL : ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
          - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2)
            * ((w₂ - w₁ - 2 * (0.86838 : ℝ)) * (0.27949 : ℝ) ^ 2 + w₁ * (0.14118 : ℝ) ^ 2))
        - ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2)) ≥ 0
    · rw [min_eq_left (by linarith only [hL])]
      linarith only [hL, hw₁, hw, hw₂, hM]
    · push_neg at hL
      rw [min_eq_right (by linarith only [hL])]
      linarith only [hL, hw₁, hw, hw₂, hM]
/-- The diameter bound of CHO Thm 2.1, finitary form: a `k`-element Sidon
set `A ⊆ [0, d]` with `0, d ∈ A` and `k ≥ 16` has
`d ≥ k² − 1.99058·k^{3/2} − 70k`. -/
set_option maxHeartbeats 1600000 in
lemma diam_bound (A : Finset ℤ) (d : ℤ)
    (hSidon : IsSidon (A : Set ℤ))
    (hA0 : ∀ a ∈ A, 0 ≤ a) (hAd : ∀ a ∈ A, a ≤ d)
    (h0 : (0 : ℤ) ∈ A) (hdmem : d ∈ A)
    (hk16 : 16 ≤ A.card) :
    (A.card : ℝ) ^ 2 - (1.99058 : ℝ) * (A.card : ℝ).sqrt ^ 3
      - 70 * (A.card : ℝ) ≤ (d : ℝ) := by
  set k : ℝ := (A.card : ℝ) with hk_def
  set u : ℝ := k.sqrt with hu_def
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hk1 : (1 : ℝ) ≤ k := by rw [hk_def]; exact_mod_cast (by omega : 1 ≤ A.card)
  have hk16r : (16 : ℝ) ≤ k := by rw [hk_def]; exact_mod_cast hk16
  have hu0 : (0 : ℝ) ≤ u := Real.sqrt_nonneg _
  have hu4 : (4 : ℝ) ≤ u := by
    have h := Real.sqrt_le_sqrt hk16r
    rwa [show (16 : ℝ).sqrt = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h
  have hu2 : u ^ 2 = k := Real.sq_sqrt hk0
  have hu1 : (1 : ℝ) ≤ u := by linarith only [hu4]
  have hd0 : (0 : ℝ) ≤ (d : ℝ) := by
    have h : (0 : ℤ) ≤ d := hAd 0 h0
    exact_mod_cast h
  have hd0z : (0 : ℤ) ≤ d := hAd 0 h0
  have hAne : A.Nonempty := ⟨0, h0⟩
  -- Lindström diameter lower bound, via the `toNat` image
  have hBne : (A.image (fun a => a.toNat)).Nonempty := hAne.image _
  have hdlo : k ^ 2 - 2 * u ^ 3 - 2 * u ^ 2 - 1 ≤ (d : ℝ) := by
    have h := nat_diam_lower (A.image (fun a => a.toNat)) hBne
      (IsSidon_toNat A hA0 hSidon) (by rwa [card_image_toNat A hA0])
    rw [card_image_toNat A hA0] at h
    have hmax : (A.image (fun a => a.toNat)).max' hBne = d.toNat :=
      image_toNat_max A hA0 hAne d hdmem hAd
    have hmin : (A.image (fun a => a.toNat)).min' hBne = 0 :=
      image_toNat_min A hA0 hAne h0
    rw [hmax, hmin] at h
    have hcast : (((d.toNat - 0 : ℕ) : ℕ) : ℝ) = (d : ℝ) := by
      rw [Nat.sub_zero]
      exact_mod_cast Int.toNat_of_nonneg hd0z
    rw [hcast, ← hu_def] at h
    have hu4' : u ^ 4 = k ^ 2 := by rw [← hu2]; ring
    rw [hu4'] at h
    exact h
  -- case split: `d ≥ k²` is trivial
  rcases le_total (d : ℝ) (k ^ 2) with hdhi | hdhi
  · -- the main case: `d ≤ k²`
    set T : ℕ := ⌊(1.07950 : ℝ) * u ^ 3⌋₊ + 1 with hT_def
    set T' : ℕ := ⌊(0.86838 : ℝ) * (T : ℝ)⌋₊ + 1 with hT'_def
    have hTlo : (1.07950 : ℝ) * u ^ 3 ≤ (T : ℝ) := by
      rw [hT_def]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    have hThi : (T : ℝ) ≤ (1.07950 : ℝ) * u ^ 3 + 1 := by
      rw [hT_def]; push_cast
      have h := Nat.floor_le (show (0 : ℝ) ≤ (1.07950 : ℝ) * u ^ 3 by positivity)
      linarith only [h]
    have hT'lo : (0.86838 : ℝ) * (T : ℝ) ≤ (T' : ℝ) := by
      rw [hT'_def]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    have hT'hi : (T' : ℝ) ≤ (0.86838 : ℝ) * (T : ℝ) + 1 := by
      rw [hT'_def]; push_cast
      have h := Nat.floor_le (show (0 : ℝ) ≤ (0.86838 : ℝ) * (T : ℝ) by positivity)
      linarith only [h]
    have hT'lo2 : (0.86838 : ℝ) * (1.07950 : ℝ) * u ^ 3 ≤ (T' : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hTlo (show (0 : ℝ) ≤ (0.86838 : ℝ) by norm_num)
      linarith only [hT'lo, h]
    have hT'hi2 : (T' : ℝ) ≤ (0.86838 : ℝ) * (1.07950 : ℝ) * u ^ 3 + 2 := by
      have h := mul_le_mul_of_nonneg_left hThi (show (0 : ℝ) ≤ (0.86838 : ℝ) by norm_num)
      nlinarith only [hT'hi, h]
    have hTpos : 0 < T := by
      have h : (0 : ℝ) < (1.07950 : ℝ) * u ^ 3 := by positivity
      have h2 : (0 : ℝ) < (T : ℝ) := by linarith only [hTlo, h]
      exact_mod_cast h2
    have hT'pos : 0 < T' := by
      have h : (0 : ℝ) < (0.86838 : ℝ) * (T : ℝ) := by positivity
      have h2 : (0 : ℝ) < (T' : ℝ) := by linarith only [hT'lo, h]
      exact_mod_cast h2
    have hT'T : T' < T := by
      have hTge : (69.088 : ℝ) ≤ (T : ℝ) := by
        have h3 : (4 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu4 3
        nlinarith only [hTlo, h3]
      have h1 : (1 : ℝ) < (1 - (0.86838 : ℝ)) * (T : ℝ) := by nlinarith only [hTge]
      have h3 : (0.86838 : ℝ) * (T : ℝ) + 1 < (T : ℝ) := by linarith only [h1]
      exact_mod_cast (lt_of_le_of_lt hT'hi h3)
    have hTd : (T : ℤ) ≤ d := by
      have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
      have hpoly : (1.07950 : ℝ) * u ^ 3 + 1 ≤ (d : ℝ) := by
        have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
        have hexp : u ^ 4 - (2 + (1.07950 : ℝ)) * u ^ 3 - 2 * u ^ 2 - 2
            = (u - 4) ^ 4 + (12.9205 : ℝ) * (u - 4) ^ 3 + (57.046 : ℝ) * (u - 4) ^ 2
              + (92.184 : ℝ) * (u - 4) + 24.912 := by ring
        have ht : (0 : ℝ) ≤ u - 4 := by linarith only [hu4]
        have hpos : (0 : ℝ) ≤ u ^ 4 - (2 + (1.07950 : ℝ)) * u ^ 3 - 2 * u ^ 2 - 2 := by
          rw [hexp]
          have h1 : (0 : ℝ) ≤ (u - 4) ^ 4 := by positivity
          have h2 : (0 : ℝ) ≤ (u - 4) ^ 3 := pow_nonneg ht 3
          have h3 : (0 : ℝ) ≤ (u - 4) ^ 2 := by positivity
          linarith only [h1, h2, h3, ht]
        linarith only [hdlo, hkk, hpos]
      have hTle : (T : ℝ) ≤ (d : ℝ) := le_trans hThi hpoly
      exact_mod_cast hTle
    -- the two means and their bounds
    set mean : ℝ := (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)) with hmean_def
    set mean' : ℝ := (A.card : ℝ) * (T' : ℝ) / ((T' : ℝ) + (d : ℝ)) with hmean'_def
    have hmean_lb := mean_lower A T d k u (1.07950 : ℝ) (by rw [hk_def]) hu2
      (by norm_num) (by norm_num) (by norm_num) hTlo hThi hdhi hd0z hu1
      (by nlinarith only [hu4])
    have hmean_ub := mean_upper A T d k u (1.07950 : ℝ) (by rw [hk_def]) hu2
      (by norm_num) (by norm_num) (by norm_num) hTlo hThi hdlo hd0z hu4
    have hmean'_lb := mean_lower_second A T' d k u (by rw [hk_def]) hu2
      hT'lo2 hT'hi2 hdhi hd0z hu4
    have hmean_pos : 0 < mean := by
      have h1 : (0 : ℝ) < (1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2 := by nlinarith only [hu4]
      have h2 : mean = (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)) := rfl
      rw [h2]
      exact lt_of_lt_of_le h1 hmean_lb
    have hmean'_pos : 0 < mean' := by
      have h2 : mean' = (A.card : ℝ) * (T' : ℝ) / ((T' : ℝ) + (d : ℝ)) := rfl
      rw [h2]
      apply div_pos _ _
      · exact mul_pos (by positivity : (0:ℝ) < (A.card:ℝ)) (by exact_mod_cast hT'pos)
      · have h1 : (0:ℝ) < (T':ℝ) := by exact_mod_cast hT'pos
        linarith only [h1, hd0]
    -- cutoffs and their ranges
    set m₁ := lowCountL A T mean 0.72720 with hm₁_def
    set m₂ := lowCountL A T mean 1.31609 with hm₂_def
    set n₁ := lowCountL (A.image (fun a => d - a)) T mean 0.72720 with hn₁_def
    set n₂ := lowCountL (A.image (fun a => d - a)) T mean 1.31609 with hn₂_def
    have hm₁T : m₁ ≤ T := by
      have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
        (fun i => (winCount A T i : ℝ) < 0.72720 * mean)
      rw [Int.card_Ico] at h
      have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
        rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
        exact Int.toNat_natCast T
      rw [hT'] at h
      exact h
    have hm₂T : m₂ ≤ T := by
      have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
        (fun i => (winCount A T i : ℝ) < 1.31609 * mean)
      rw [Int.card_Ico] at h
      have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
        rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
        exact Int.toNat_natCast T
      rw [hT'] at h
      exact h
    have hn₁T : n₁ ≤ T := by
      have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
        (fun i => (winCount (A.image (fun a => d - a)) T i : ℝ) < 0.72720 * mean)
      rw [Int.card_Ico] at h
      have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
        rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
        exact Int.toNat_natCast T
      rw [hT'] at h
      exact h
    have hn₂T : n₂ ≤ T := by
      have h := Finset.card_filter_le (Finset.Ico (1 : ℤ) ((T : ℤ) + 1))
        (fun i => (winCount (A.image (fun a => d - a)) T i : ℝ) < 1.31609 * mean)
      rw [Int.card_Ico] at h
      have hT' : ((T : ℤ) + 1 - 1).toNat = T := by
        rw [show (T : ℤ) + 1 - 1 = (T : ℤ) by ring]
        exact Int.toNat_natCast T
      rw [hT'] at h
      exact h
    have hm₁₂ : m₁ ≤ m₂ := lowCountL_mono A T mean (le_of_lt hmean_pos) (by norm_num)
    have hn₁₂ : n₁ ≤ n₂ := lowCountL_mono (A.image (fun a => d - a)) T mean
      (le_of_lt hmean_pos) (by norm_num)
    set w₁ : ℝ := ((m₁ + n₁ : ℕ) : ℝ) / T with hw₁_def
    set w₂ : ℝ := ((m₂ + n₂ : ℕ) : ℝ) / T with hw₂_def
    have hw₁0 : (0 : ℝ) ≤ w₁ := by
      rw [hw₁_def]; positivity
    have hw₁₂ : w₁ ≤ w₂ := by
      rw [hw₁_def, hw₂_def]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.add_le_add hm₁₂ hn₁₂)
    have hw₂2 : w₂ ≤ 2 := by
      rw [hw₂_def]
      have h : ((m₂ + n₂ : ℕ) : ℝ) ≤ 2 * (T : ℝ) := by
        have h1 : (m₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm₂T
        have h2 : (n₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hn₂T
        push_cast
        linarith only [h1, h2]
      rw [div_le_iff₀ (by exact_mod_cast hTpos : (0:ℝ) < (T:ℝ))]
      linarith only [h]
    -- BOUND (1): `V ≥ coeff·τ³·u⁵ − u⁴`
    have hmean_eq : mean = (A.card : ℝ) * (T : ℝ) / ((T : ℝ) + (d : ℝ)) := rfl
    have hV1 := varV_lower_one A T d mean hA0 hAd hTpos hd0z hmean_pos hTd hmean_eq
    set coeff : ℝ := w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2 with hcoeff_def
    have hcoeff0 : (0 : ℝ) ≤ coeff := by
      rw [hcoeff_def]
      have h1 : (0:ℝ) ≤ w₁ * (1 - 0.72720) ^ 2 := by positivity
      have h2 : (0:ℝ) ≤ (2 - w₂) * (1.31609 - 1) ^ 2 := by
        apply mul_nonneg _ (by positivity)
        linarith only [hw₂2]
      exact add_nonneg h1 h2
    have hcoeff_le : coeff ≤ 2 * (1 - 0.72720) ^ 2 + 2 * (1.31609 - 1) ^ 2 := by
      rw [hcoeff_def]
      have h1 : w₁ * (1 - 0.72720) ^ 2 ≤ 2 * (1 - 0.72720) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [hw₁0, hw₂2, hw₁₂]
      have h2 : (2 - w₂) * (1.31609 - 1) ^ 2 ≤ 2 * (1.31609 - 1) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        linarith only [hw₁0, hw₁₂]
      exact add_le_add h1 h2
    have hV1' : coeff * (1.07950 : ℝ) ^ 3 * u ^ 5 - 1 * u ^ 4 ≤ varV A T d := by
      have hTmean : (1.07950 : ℝ) * u ^ 3 * ((1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2) ^ 2
          ≤ (T : ℝ) * mean ^ 2 := by
        have h1 : (1.07950 : ℝ) * u ^ 3 ≤ (T : ℝ) := hTlo
        have h2 : ((1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2) ^ 2 ≤ mean ^ 2 := by
          apply pow_le_pow_left₀ _ hmean_lb 2
          nlinarith only [hu4]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have h3 : (1.07950 : ℝ) * u ^ 3 * ((1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2) ^ 2
          = (1.07950 : ℝ) ^ 3 * u ^ 5 - 2 * (1.07950 : ℝ) ^ 4 * u ^ 4
            + (1.07950 : ℝ) ^ 5 * u ^ 3 := by ring
      have h4 : coeff * (1.07950 : ℝ) ^ 3 * u ^ 5 - 1 * u ^ 4
          ≤ coeff * ((T : ℝ) * mean ^ 2) := by
        have h5 : coeff * (1.07950 : ℝ) ^ 3 * u ^ 5 - 1 * u ^ 4
            ≤ coeff * ((1.07950 : ℝ) ^ 3 * u ^ 5 - 2 * (1.07950 : ℝ) ^ 4 * u ^ 4) := by
          have h6 : coeff * 2 * (1.07950 : ℝ) ^ 4 ≤ 1 := by
            have h7 : 2 * (1.07950 : ℝ) ^ 4
                * (2 * (1 - 0.72720) ^ 2 + 2 * (1.31609 - 1) ^ 2) ≤ 1 := by norm_num
            nlinarith only [hcoeff0, hcoeff_le, h7]
          nlinarith only [hcoeff0, h6, hu0,
            mul_le_mul_of_nonneg_right h6 (pow_nonneg hu0 4)]
        have h7 : coeff * ((1.07950 : ℝ) ^ 3 * u ^ 5 - 2 * (1.07950 : ℝ) ^ 4 * u ^ 4)
            ≤ coeff * ((1.07950 : ℝ) * u ^ 3 * ((1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hcoeff0
          rw [h3]
          have h8 : (0:ℝ) ≤ (1.07950 : ℝ) ^ 5 * u ^ 3 := by positivity
          linarith only [h8]
        have h9 : coeff * ((1.07950 : ℝ) * u ^ 3 * ((1.07950 : ℝ) * u - (1.07950 : ℝ) ^ 2) ^ 2)
            ≤ coeff * ((T : ℝ) * mean ^ 2) :=
          mul_le_mul_of_nonneg_left hTmean hcoeff0
        linarith only [h5, h7, h9]
      have h10 : coeff * ((T : ℝ) * mean ^ 2)
          = (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2) * (T : ℝ) * mean ^ 2 := by
        rw [hcoeff_def]; ring
      have h11 : (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2) * (T : ℝ) * mean ^ 2
          ≤ varV A T d :=
        hV1
      linarith only [h4, h10, h11]
    -- cor12, bound (1)
    have hB1 := cor12 A T d hA0 hAd hSidon hTpos hd0z (by omega : 1 ≤ A.card)
      (1.07950 : ℝ) (by norm_num) (coeff * (1.07950 : ℝ) ^ 3) 1
      (mul_nonneg hcoeff0 (by positivity)) (by norm_num) 1 (by norm_num) hTlo hThi hV1'
    -- hB1 : k^2 - (τ + 1/τ - coeff·τ³/τ²)·sqrt^3 - (1/τ² + coeff·τ³·(2τ+1)/τ⁴ + 1)·k ≤ d
    -- rewrite in terms of `u` and `B₁`
    have hsqrt : (A.card : ℝ).sqrt = u := by rw [← hk_def, ← hu_def]
    rw [hsqrt] at hB1
    have hB1' : k ^ 2 - ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2)) * u ^ 3
        - 3 * k ≤ (d : ℝ) := by
      have hO1 : 1 / (1.07950 : ℝ) ^ 2
          + coeff * (1.07950 : ℝ) ^ 3 * (2 * 1 * (1.07950 : ℝ) + 1 ^ 2) / (1.07950 : ℝ) ^ 4 + 1
          ≤ 3 := by
        have h1 : 1 / (1.07950 : ℝ) ^ 2
            + coeff * (1.07950 : ℝ) ^ 3 * (2 * 1 * (1.07950 : ℝ) + 1 ^ 2) / (1.07950 : ℝ) ^ 4 + 1
            = 1 / (1.07950 : ℝ) ^ 2 + coeff * (2 * (1.07950 : ℝ) + 1) / (1.07950 : ℝ) + 1 := by
          field_simp
        rw [h1]
        have h2 : coeff * (2 * (1.07950 : ℝ) + 1) / (1.07950 : ℝ)
            ≤ (2 * (1 - 0.72720) ^ 2 + 2 * (1.31609 - 1) ^ 2) * (2 * (1.07950 : ℝ) + 1) / (1.07950 : ℝ) := by
          apply div_le_div_of_nonneg_right _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hcoeff_le (by norm_num)
        have h3 : 1 / (1.07950 : ℝ) ^ 2
            + (2 * (1 - 0.72720) ^ 2 + 2 * (1.31609 - 1) ^ 2) * (2 * (1.07950 : ℝ) + 1) / (1.07950 : ℝ) + 1
            ≤ 3 := by norm_num
        linarith only [h2, h3]
      have hB1v : (1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - coeff * (1.07950 : ℝ) ^ 3 / (1.07950 : ℝ) ^ 2
          = (1.07950 : ℝ) + 1 / (1.07950 : ℝ)
            - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2) := by
        rw [hcoeff_def]
        field_simp
      rw [hB1v] at hB1
      have h4 : (1 / (1.07950 : ℝ) ^ 2
          + coeff * (1.07950 : ℝ) ^ 3 * (2 * 1 * (1.07950 : ℝ) + 1 ^ 2) / (1.07950 : ℝ) ^ 4 + 1) * k
          ≤ 3 * k := by
        apply mul_le_mul_of_nonneg_right hO1 hk0
      linarith only [hB1, h4]
    -- BOUND (2): `V′ ≥ coeff′·τ³·u⁵ − 30u⁴`
    have hmean'_eq : mean' = (A.card : ℝ) * (T' : ℝ) / ((T' : ℝ) + (d : ℝ)) := rfl
    have hTd2 : 2 * (T : ℤ) + 2 ≤ d + (T' : ℤ) := by
      have h1 : (2 : ℝ) * (T : ℝ) + 2 ≤ (d : ℝ) + (T' : ℝ) := by
        have hkk : k ^ 2 = u ^ 4 := by rw [← hu2]; ring
        have hexp : u ^ 4
            - (2 + 2 * (1.07950 : ℝ) - (0.86838 : ℝ) * (1.07950 : ℝ)) * u ^ 3
            - 2 * u ^ 2 - 5
            = (u - 4) ^ 4 + (12.77841621 : ℝ) * (u - 4) ^ 3
              + (55.34099452 : ℝ) * (u - 4) ^ 2
              + (85.36397808 : ℝ) * (u - 4) + 12.81863744 := by ring
        have ht : (0 : ℝ) ≤ u - 4 := by linarith only [hu4]
        have hpos : (0 : ℝ) ≤ u ^ 4
            - (2 + 2 * (1.07950 : ℝ) - (0.86838 : ℝ) * (1.07950 : ℝ)) * u ^ 3
            - 2 * u ^ 2 - 5 := by
          rw [hexp]
          have h2 : (0 : ℝ) ≤ (u - 4) ^ 4 := by positivity
          have h3 : (0 : ℝ) ≤ (u - 4) ^ 3 := pow_nonneg ht 3
          have h4 : (0 : ℝ) ≤ (u - 4) ^ 2 := by positivity
          linarith only [h2, h3, h4, ht]
        linarith only [hdlo, hThi, hT'lo2, hkk, hpos]
      exact_mod_cast h1
    have hV2 := varV_lower_two A T T' d mean mean' u hA0 hAd hTpos hT'pos hT'T hd0z
      hmean_pos hmean'_pos hTd hTd2 hmean_eq hmean'_eq hu4 hmean_ub hmean'_lb
    set coeff' : ℝ := max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2
      + w₁ * (0.14118 : ℝ) ^ 2 with hcoeff'_def
    have hcoeff'0 : (0 : ℝ) ≤ coeff' := by
      rw [hcoeff'_def]
      have h1 : (0:ℝ) ≤ max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2 := by positivity
      have h2 : (0:ℝ) ≤ w₁ * (0.14118 : ℝ) ^ 2 := by positivity
      exact add_nonneg h1 h2
    have hV2' : coeff' * (1.07950 : ℝ) ^ 3 * u ^ 5 - 30 * u ^ 4 ≤ varV A T' d := by
      -- massage `hV2` into the cor12 form
      have hMge : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
          + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0
          ≥ max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (T : ℝ) - 2 := by
        have hsum : ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) + ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ))
            = (w₂ - w₁) * (T : ℝ) - 2 * (T' : ℝ) := by
          rw [hw₁_def, hw₂_def]
          have hTne : ((T : ℝ)) ≠ 0 := by exact_mod_cast hTpos.ne'
          field_simp
          push_cast
          ring
        have hT'le : (T' : ℝ) ≤ (0.86838 : ℝ) * (T : ℝ) + 1 := hT'hi
        have h1 : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
            + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0
            ≥ max (((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) + ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ))) 0 := by
          have h2 : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0
              ≥ ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) + ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) := by
            exact add_le_add (le_max_left _ _) (le_max_left _ _)
          have h3 : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 ≥ 0 := by
            exact add_nonneg (le_max_right _ _) (le_max_right _ _)
          exact max_le_iff.mpr ⟨h2, h3⟩
        have h2 : max (((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) + ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ))) 0
            ≥ max ((w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2) 0 := by
          apply max_le_max_right
          · exact le_max_left _ _
          · -- (w₂−w₁)T − 2cT − 2 ≤ (m₂−m₁−T′) + (n₂−n₁−T′)
            rw [hsum]
            have h4 : (w₂ - w₁) * (T : ℝ) - 2 * (T' : ℝ)
                ≥ (w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2 := by
              have h5 : 2 * (T' : ℝ) ≤ 2 * ((0.86838 : ℝ) * (T : ℝ) + 1) := by linarith only [hT'le]
              nlinarith only [h5]
            exact h4
        have h3 : max ((w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2) 0
            ≥ max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (T : ℝ) - 2 := by
          rcases le_total (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 with hcase | hcase
          · rw [max_eq_right hcase]
            have h4 : max ((w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2) 0 ≥ 0 := le_max_right _ _
            have h5 : (0:ℝ) * (T:ℝ) - 2 = -2 := by ring
            rw [h5]
            exact le_trans (by norm_num : (-2:ℝ) ≤ 0) h4
          · rw [max_eq_left hcase]
            have h4 : max ((w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2) 0
                ≥ (w₂ - w₁ - 2 * (0.86838 : ℝ)) * (T : ℝ) - 2 := le_max_left _ _
            exact h4
        exact le_trans h3 (le_trans h2 h1)
      have hLle : ((m₁ : ℝ) + (n₁ : ℝ)) = w₁ * (T : ℝ) := by
        rw [hw₁_def]
        have hTne : ((T : ℝ)) ≠ 0 := by exact_mod_cast hTpos.ne'
        field_simp
        push_cast
        ring
      have hMle : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
          + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 ≤ 2 * (T : ℝ) := by
        have h1 : max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0 ≤ (T : ℝ) := by
          rw [max_le_iff]
          constructor
          · have h2 : (m₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hm₂T
            have h3 : (0:ℝ) ≤ (m₁ : ℝ) := by positivity
            have h4 : (0:ℝ) ≤ (T' : ℝ) := by positivity
            linarith only [h2, h3, h4]
          · exact_mod_cast hTpos.le
        have h2 : max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 ≤ (T : ℝ) := by
          rw [max_le_iff]
          constructor
          · have h3 : (n₂ : ℝ) ≤ (T : ℝ) := by exact_mod_cast hn₂T
            have h4 : (0:ℝ) ≤ (n₁ : ℝ) := by positivity
            have h5 : (0:ℝ) ≤ (T' : ℝ) := by positivity
            linarith only [h3, h4, h5]
          · exact_mod_cast hTpos.le
        linarith only [h1, h2]
      have hLle2 : ((m₁ : ℝ) + (n₁ : ℝ)) ≤ 2 * (T : ℝ) := by
        rw [hLle]
        have h1 : w₁ ≤ 2 := le_trans hw₁₂ hw₂2
        have h2 : (0:ℝ) ≤ (T:ℝ) := by positivity
        nlinarith only [h1, h2]
      -- main estimate: V′ ≥ coeff′·τ³·u⁵ − 30u⁴
      have hmain : coeff' * (1.07950 : ℝ) ^ 3 * u ^ 5 - 30 * u ^ 4
          ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
            + ((m₁ : ℝ) + (n₁ : ℝ))
              * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u) := by
        have hδ2 : (0:ℝ) ≤ (0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 := by positivity
        have hδ1 : (0:ℝ) ≤ (0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 := by positivity
        have hTge : (1.07950 : ℝ) * u ^ 3 ≤ (T : ℝ) := hTlo
        have hstep1 : (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
              * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
            ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by
          have h5 : max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (T : ℝ)
              ≤ max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
                + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 + 2 := by linarith only [hMge]
          have h6 : (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
                * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
              = (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (T : ℝ))
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by ring
          rw [h6]
          have h7 : (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (T : ℝ))
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
              ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
                + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 + 2)
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) :=
            mul_le_mul_of_nonneg_right h5 hδ2
          have h8 : (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
                + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0 + 2)
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
              = (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
                + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
                + 2 * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by ring
          rw [h8] at h7
          linarith only [h7, hδ2]
        have hstep2 : (w₁ * (0.14118 : ℝ) ^ 2) * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
            ≤ ((m₁ : ℝ) + (n₁ : ℝ)) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by
          rw [hLle]
          ring_nf
        -- assemble with the error terms
        have herr : (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0) * (4 * u)
            + ((m₁ : ℝ) + (n₁ : ℝ)) * (2 * u) ≤ 13 * u ^ 4 := by
          have h9 : (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0) * (4 * u)
              ≤ 2 * (T : ℝ) * (4 * u) := by
            apply mul_le_mul_of_nonneg_right hMle (by positivity)
          have h10 : ((m₁ : ℝ) + (n₁ : ℝ)) * (2 * u) ≤ 2 * (T : ℝ) * (2 * u) := by
            apply mul_le_mul_of_nonneg_right hLle2 (by positivity)
          have h11 : 2 * (T : ℝ) * (4 * u) + 2 * (T : ℝ) * (2 * u) ≤ 13 * u ^ 4 := by
            have h12 : (T : ℝ) ≤ (1.07950 : ℝ) * u ^ 3 + 1 := hThi
            have h13 : (0:ℝ) ≤ u := hu0
            nlinarith only [h12, h13, hu4, sq_nonneg (u - 4),
              mul_nonneg (sub_nonneg.mpr hu4) (show (0:ℝ) ≤ u ^ 3 by positivity)]
          linarith only [h9, h10, h11]
        have hcoeff'exp : coeff' * (1.07950 : ℝ) ^ 3 * u ^ 5
            = (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
                * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
              + (w₁ * (0.14118 : ℝ) ^ 2) * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
              - (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
                * (((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) - (1.07950 : ℝ) ^ 3 * u ^ 5)
              - (w₁ * (0.14118 : ℝ) ^ 2)
                * (((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) - (1.07950 : ℝ) ^ 3 * u ^ 5) := by
          rw [hcoeff'_def]; ring
        -- the two `T ≥ τu³` corrections are nonnegative and small
        have hcorr1 : (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
              * (((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) - (1.07950 : ℝ) ^ 3 * u ^ 5) ≥ 0 := by
          apply mul_nonneg _ _
          · positivity
          · have h14 : ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) ≥ (1.07950 : ℝ) ^ 3 * u ^ 5 := by
              have h15 : (1.07950 : ℝ) * u ^ 3 ≤ (T : ℝ) := hTge
              nlinarith only [h15, hu0]
            linarith only [h14]
        have hcorr2 : (w₁ * (0.14118 : ℝ) ^ 2)
              * (((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) - (1.07950 : ℝ) ^ 3 * u ^ 5) ≥ 0 := by
          apply mul_nonneg _ _
          · positivity
          · have h14 : ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ) ≥ (1.07950 : ℝ) ^ 3 * u ^ 5 := by
              have h15 : (1.07950 : ℝ) * u ^ 3 ≤ (T : ℝ) := hTge
              nlinarith only [h15, hu0]
            linarith only [h14]
        -- `coeff′·τ³u⁵` is at most the main terms plus the `2δ²τ²u²` slack
        have hmain2 : coeff' * (1.07950 : ℝ) ^ 3 * u ^ 5
            ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
            + ((m₁ : ℝ) + (n₁ : ℝ)) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
            + 2 * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by
          rw [hcoeff'exp]
          have h16 : (max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2)
                * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
              ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
                + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
                * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
              + 2 * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := by
            exact hstep1
          have h17 : (w₁ * (0.14118 : ℝ) ^ 2) * ((1.07950 : ℝ) * u) ^ 2 * (T : ℝ)
              ≤ ((m₁ : ℝ) + (n₁ : ℝ)) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) := hstep2
          linarith only [h16, h17, hcorr1, hcorr2]
        -- combine: V′ ≥ main − error ≥ coeff′τ³u⁵ − (13 + 2δ₂²τ²u²/u⁴·...) — bound the slack by 30u⁴
        have hfinal : coeff' * (1.07950 : ℝ) ^ 3 * u ^ 5 - 30 * u ^ 4
            ≤ (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
            + ((m₁ : ℝ) + (n₁ : ℝ))
              * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u) := by
          have h18 : (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 4 * u)
              = (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0)
              * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
              - (max ((m₂ : ℝ) - (m₁ : ℝ) - (T' : ℝ)) 0
              + max ((n₂ : ℝ) - (n₁ : ℝ) - (T' : ℝ)) 0) * (4 * u) := by ring
          have h19 : ((m₁ : ℝ) + (n₁ : ℝ))
              * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2 - 2 * u)
              = ((m₁ : ℝ) + (n₁ : ℝ)) * ((0.14118 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2)
              - ((m₁ : ℝ) + (n₁ : ℝ)) * (2 * u) := by ring
          rw [h18, h19]
          have h20 : 2 * ((0.27949 : ℝ) ^ 2 * ((1.07950 : ℝ) * u) ^ 2) ≤ 17 * u ^ 4 := by
            nlinarith only [hu4, sq_nonneg (u - 4),
              mul_nonneg (sub_nonneg.mpr hu4) (show (0:ℝ) ≤ u ^ 2 by positivity)]
          linarith only [hmain2, herr, h20]
        exact le_trans hfinal hV2
    -- cor12, bound (2) with `τ ↦ cτ`, `v = coeff′·τ³`, `C₂ = 30`, `E = 2`
    have hB2 := cor12 A T' d hA0 hAd hSidon hT'pos hd0z (by omega : 1 ≤ A.card)
      ((0.86838 : ℝ) * (1.07950 : ℝ)) (by positivity)
      (coeff' * (1.07950 : ℝ) ^ 3) 30 (mul_nonneg hcoeff'0 (by positivity))
      (by norm_num) 2 (by norm_num)
      (by rw [hsqrt]; exact hT'lo2) (by rw [hsqrt]; exact hT'hi2) hV2'
    rw [hsqrt] at hB2
    have hB2' : k ^ 2 - ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
          - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff') * u ^ 3
        - 70 * k ≤ (d : ℝ) := by
      have hO2 : 30 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
          + coeff' * (1.07950 : ℝ) ^ 3 * (2 * 2 * ((0.86838 : ℝ) * (1.07950 : ℝ)) + 2 ^ 2)
            / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 4 + 2 ≤ 70 := by
        have h1 : coeff' ≤ 2 * (0.27949 : ℝ) ^ 2 + 2 * (0.14118 : ℝ) ^ 2 := by
          rw [hcoeff'_def]
          have h2 : max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2
              ≤ 2 * (0.27949 : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h3 : max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 ≤ 2 := by
              rw [max_le_iff]
              constructor
              · have h4 : w₂ ≤ 2 := hw₂2
                have h5 : (0:ℝ) ≤ w₁ := hw₁0
                linarith only [h4, h5]
              · norm_num
            exact h3
          have h4 : w₁ * (0.14118 : ℝ) ^ 2 ≤ 2 * (0.14118 : ℝ) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact le_trans hw₁₂ hw₂2
          exact add_le_add h2 h4
        have h2 : 30 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
            + coeff' * (1.07950 : ℝ) ^ 3 * (2 * 2 * ((0.86838 : ℝ) * (1.07950 : ℝ)) + 2 ^ 2)
              / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 4 + 2
            ≤ 30 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
            + (2 * (0.27949 : ℝ) ^ 2 + 2 * (0.14118 : ℝ) ^ 2) * (1.07950 : ℝ) ^ 3
              * (2 * 2 * ((0.86838 : ℝ) * (1.07950 : ℝ)) + 2 ^ 2)
              / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 4 + 2 := by
          apply add_le_add (add_le_add le_rfl _ le_rfl)
          apply div_le_div_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right h1 (by positivity)
        have h3 : 30 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
            + (2 * (0.27949 : ℝ) ^ 2 + 2 * (0.14118 : ℝ) ^ 2) * (1.07950 : ℝ) ^ 3
              * (2 * 2 * ((0.86838 : ℝ) * (1.07950 : ℝ)) + 2 ^ 2)
              / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 4 + 2 ≤ 70 := by norm_num
        linarith only [h2, h3]
      have hB2v : (0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
          - coeff' * (1.07950 : ℝ) ^ 3 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
          = (0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
            - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff' := by
        field_simp
        ring
      rw [hB2v] at hB2
      have h4 : (30 / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 2
          + coeff' * (1.07950 : ℝ) ^ 3 * (2 * 2 * ((0.86838 : ℝ) * (1.07950 : ℝ)) + 2 ^ 2)
            / ((0.86838 : ℝ) * (1.07950 : ℝ)) ^ 4 + 2) * k ≤ 70 * k := by
        apply mul_le_mul_of_nonneg_right hO2 (by positivity)
      linarith only [hB2, h4]
    -- dichotomy + finish
    have hcoeff'_eq : coeff' = max (w₂ - w₁ - 2 * (0.86838 : ℝ)) 0 * (0.27949 : ℝ) ^ 2
        + w₁ * (0.14118 : ℝ) ^ 2 := rfl
    have hcoeff_eq : coeff = w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2 := rfl
    have hdich := dichotomy_bound w₁ w₂ hw₁0 hw₁₂ hw₂2
    have hB1'' : k ^ 2 - ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2)) * u ^ 3
        - 70 * k ≤ (d : ℝ) := by
      have h5 : (3:ℝ) * k ≤ 70 * k := by
        apply mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith only [hB1', h5]
    have hfin : k ^ 2 - (1.99058 : ℝ) * u ^ 3 - 70 * k ≤ (d : ℝ) := by
      rcases le_total ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
          - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2))
        ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
          - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff') with hcase | hcase
      · have h6 : ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
            - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2))
            ≤ (1.99058 : ℝ) := by
          have h7 := min_le_left ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
            - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2))
            ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
              - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff')
          rw [hcoeff'_eq] at h7
          exact le_trans h7 hdich
        have h8 : (1.99058 : ℝ) * u ^ 3
            ≥ ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
              - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2)) * u ^ 3 := by
          apply mul_le_mul_of_nonneg_right h6 (by positivity)
        linarith only [hB1'', h8]
      · have h6 : ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
            - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff')
            ≤ (1.99058 : ℝ) := by
          have h7 := min_le_right ((1.07950 : ℝ) + 1 / (1.07950 : ℝ)
            - (1.07950 : ℝ) * (w₁ * (1 - 0.72720) ^ 2 + (2 - w₂) * (1.31609 - 1) ^ 2))
            ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
              - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff')
          rw [hcoeff'_eq] at h7
          exact le_trans h7 hdich
        have h8 : (1.99058 : ℝ) * u ^ 3
            ≥ ((0.86838 : ℝ) * (1.07950 : ℝ) + 1 / ((0.86838 : ℝ) * (1.07950 : ℝ))
              - ((1.07950 : ℝ) / (0.86838 : ℝ) ^ 2) * coeff') * u ^ 3 := by
          apply mul_le_mul_of_nonneg_right h6 (by positivity)
        linarith only [hB2', h8]
    -- convert back to `sqrt` form
    have hfin2 : (A.card : ℝ) ^ 2 - (1.99058 : ℝ) * (A.card : ℝ).sqrt ^ 3
        - 70 * (A.card : ℝ) ≤ (d : ℝ) := by
      rw [← hk_def, ← hu_def]
      exact hfin
    exact hfin2
  · -- trivial case: `d > k²`
    have h1 : (0 : ℝ) ≤ (1.99058 : ℝ) * (A.card : ℝ).sqrt ^ 3 := by positivity
    have h2 : (0 : ℝ) ≤ 70 * (A.card : ℝ) := by positivity
    have h3 : (A.card : ℝ).sqrt ^ 3 = u ^ 3 := by rw [hu_def]
    rw [h3]
    linarith only [hdhi, h1, h2]
/-- A Sidon set of natural numbers stays Sidon when shifted down to start
at `0` (as a set of integers). -/
lemma IsSidon_image_int_sub (B : Finset ℕ) (m : ℕ) (hSidon : IsSidon (B : Set ℕ)) :
    IsSidon (((B.image (fun b : ℕ => (b : ℤ) - (m : ℤ))) : Finset ℤ) : Set ℤ) := by
  intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ hsum
  rw [Finset.coe_image, Set.mem_image] at ha₁ ha₂ ha₃ ha₄
  obtain ⟨b₁, hb₁, rfl⟩ := ha₁
  obtain ⟨b₂, hb₂, rfl⟩ := ha₂
  obtain ⟨b₃, hb₃, rfl⟩ := ha₃
  obtain ⟨b₄, hb₄, rfl⟩ := ha₄
  have h2 : b₁ + b₃ = b₂ + b₄ := by
    have h3 : ((b₁ : ℤ) + (b₃ : ℤ)) = ((b₂ : ℤ) + (b₄ : ℤ)) := by linarith only [hsum]
    exact_mod_cast h3
  have h4 := hSidon b₁ hb₁ b₂ hb₂ b₃ hb₃ b₄ hb₄ h2
  rcases h4 with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact Or.inl ⟨by rw [h], by rw [h']⟩
  · exact Or.inr ⟨by rw [h], by rw [h']⟩

/-- **Carter–Hunter–O'Bryant §2, finitary form (Svyable-only variant).**
The hand-verifiable bound `b ≤ 1.99058` gives, via Prop 1.3,
`h(N) ≤ √N + 0.99529·N^{1/4} + O(1)`.

This is NOT the formal-conjectures variant `carter_hunter_obryant`
(coefficient `0.98183`, which needs the §3 verified-LP pipeline);
`0.99529 = 1.99058 / 2` is the hand-verifiable §2 coefficient, a genuine
new record beating O'Bryant's `0.99703`. -/
set_option maxHeartbeats 1600000 in
theorem cho_s2 : ∃ C : ℝ, ∀ᶠ N in atTop,
    (h N : ℝ) ≤ (N : ℝ).sqrt + (0.99529 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + C := by
  refine ⟨140, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨16, fun N hN => ?_⟩
  have hN16 : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith only [hN16]
  set s : ℝ := (N : ℝ).sqrt with hs_def
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hq_def
  have hs0 : (0 : ℝ) ≤ s := Real.sqrt_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Real.rpow_nonneg (le_of_lt hNpos) _
  have hs2 : s ^ 2 = (N : ℝ) := Real.sq_sqrt (le_of_lt hNpos)
  have hq2 : q ^ 2 = s := by
    rw [hq_def, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hNpos),
      show (4⁻¹ : ℝ) * ((2 : ℕ) : ℝ) = (1 / 2 : ℝ) by norm_num, hs_def, Real.sqrt_eq_rpow]
  have hq4 : q ^ 4 = (N : ℝ) := by
    have h : q ^ 4 = (q ^ 2) ^ 2 := by ring
    rw [h, hq2, hs2]
  have hs4 : (4 : ℝ) ≤ s := by
    have h := Real.sqrt_le_sqrt hN16
    rwa [show (16 : ℝ).sqrt = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h
  have hq2' : (2 : ℝ) ≤ q := by
    nlinarith only [hq2, hs4, hq0, sq_nonneg (q - 2)]
  have hsq : s * q = (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [hs_def, hq_def, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity : (0:ℝ) < (N:ℝ)),
      show (1 / 2 : ℝ) + 4⁻¹ = 3 / 4 by norm_num]
  -- `k := h N`
  by_cases hk16 : 16 ≤ h N
  · obtain ⟨B, hBsub, hBcard, hBSidon⟩ :=
      (Finset.le_maxSidonSubsetCard_iff (h N) (by omega : 0 < h N)
        (Finset.Icc 1 N)).mp le_rfl
    have hBne : B.Nonempty := by
      rw [← Finset.card_pos]
      rw [hBcard]
      omega
    set m : ℕ := B.min' hBne with hm_def
    set d : ℤ := (B.max' hBne : ℤ) - (m : ℤ) with hd_def
    set A : Finset ℤ := B.image (fun b : ℕ => (b : ℤ) - (m : ℤ)) with hA_def
    have hcardA : A.card = h N := by
      rw [hA_def, Finset.card_image_of_injective]
      · exact hBcard
      · intro x y hxy
        simp only at hxy
        exact_mod_cast (by linarith only [hxy] : (x : ℤ) = (y : ℤ))
    have hSidonA : IsSidon (A : Set ℤ) := IsSidon_image_int_sub B m hBSidon
    have h0A : (0 : ℤ) ∈ A := by
      rw [hA_def, Finset.mem_image]
      exact ⟨m, Finset.min'_mem B hBne, by simp⟩
    have hdA : d ∈ A := by
      rw [hA_def, Finset.mem_image]
      exact ⟨B.max' hBne, Finset.max'_mem B hBne, by simp [hd_def]⟩
    have hA0 : ∀ a ∈ A, 0 ≤ a := by
      intro a ha
      rw [hA_def, Finset.mem_image] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h1 : m ≤ b := Finset.min'_le B b hb
      have h2 : ((m : ℤ)) ≤ (b : ℤ) := by exact_mod_cast h1
      linarith only [h2]
    have hAd : ∀ a ∈ A, a ≤ d := by
      intro a ha
      rw [hA_def, Finset.mem_image] at ha
      obtain ⟨b, hb, rfl⟩ := ha
      have h1 : b ≤ B.max' hBne := Finset.le_max' B b hb
      have h2 : (b : ℤ) ≤ (B.max' hBne : ℤ) := by exact_mod_cast h1
      rw [hd_def]
      linarith only [h2]
    have hdN : (d : ℝ) ≤ (N : ℝ) - 1 := by
      have h1 : B.max' hBne ≤ N := by
        have h2 := Finset.max'_mem B hBne
        have h3 := hBsub h2
        rw [Finset.mem_Icc] at h3
        exact h3.2
      have h4 : 1 ≤ m := by
        have h5 := Finset.min'_mem B hBne
        have h6 := hBsub h5
        rw [Finset.mem_Icc] at h6
        exact h6.1
      have h8 : ((B.max' hBne : ℤ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      have h9 : (1 : ℝ) ≤ ((m : ℤ) : ℝ) := by exact_mod_cast h4
      rw [hd_def]
      push_cast
      push_cast at h8 h9
      linarith only [h8, h9]
    -- apply the diameter bound
    have hdiam := diam_bound A d hSidonA hA0 hAd h0A hdA
      (by rw [hcardA]; exact hk16)
    rw [hcardA] at hdiam
    -- `u = √k`, `u³ ≤ N^{3/4} + 2(s+q) + 1`
    set kk : ℝ := (h N : ℝ) with hkk_def
    set uu : ℝ := kk.sqrt with huu_def
    have hkk0 : (0 : ℝ) ≤ kk := by positivity
    have huu2 : uu ^ 2 = kk := Real.sq_sqrt hkk0
    have hku : kk ≤ s + q + 1 := by
      have h := lindstrom N
      rw [hkk_def]
      exact h
    have huu_le : uu ≤ q + 1 := by
      have h1 : uu ≤ (s + q + 1).sqrt := by
        rw [huu_def]
        exact Real.sqrt_le_sqrt hku
      have h2 : (s + q + 1).sqrt ≤ q + 1 := by
        have h3 : s + q + 1 ≤ (q + 1) ^ 2 := by
          have h4 : s = q ^ 2 := hq2.symm
          nlinarith only [h4, hq0]
        have h5 : (s + q + 1).sqrt ≤ ((q + 1) ^ 2).sqrt :=
          Real.sqrt_le_sqrt h3
        rwa [Real.sqrt_sq (by linarith only [hq0])] at h5
      exact le_trans h1 h2
    have huu3 : uu ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) + 2 * (s + q) + 1 := by
      have h1 : uu ^ 3 = kk * uu := by rw [← huu2]; ring
      rw [h1]
      have h2 : kk * uu ≤ (s + q + 1) * (q + 1) :=
        mul_le_mul hku huu_le (by positivity) (by linarith only [hs0, hq0])
      have h3 : (s + q + 1) * (q + 1)
          = (N : ℝ) ^ (3 / 4 : ℝ) + 2 * (s + q) + 1 := by
        have h4 : s = q ^ 2 := hq2.symm
        have h5 : s * q = (N : ℝ) ^ (3 / 4 : ℝ) := hsq
        have h6 : q ^ 3 = (N : ℝ) ^ (3 / 4 : ℝ) := by
          have h7 : q ^ 3 = q ^ 2 * q := by ring
          rw [h7, hq2, hsq]
        rw [h4]
        linear_combination h6
      linarith only [h2, h3]
    -- contradiction step: assume `k > s + 0.99529q + 140`
    by_contra hcon
    push_neg at hcon
    have hks : s + (0.99529 : ℝ) * q + 140 < kk := hcon
    have hksq : kk ^ 2 - (N : ℝ) > (1.99058 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ) + 2 * 140 * s := by
      have h1 : kk ^ 2 - (N : ℝ) = (kk - s) * (kk + s) := by
        rw [← hs2]; ring
      rw [h1]
      have h2 : ((0.99529 : ℝ) * q + 140) * (2 * s) < (kk - s) * (kk + s) := by
        apply mul_lt_mul _ _ _ _
        · linarith only [hks, hq0]
        · linarith only [hks, hs0, hq0]
        · positivity
        · linarith only [hks, hq0]
      have h3 : ((0.99529 : ℝ) * q + 140) * (2 * s)
          = (1.99058 : ℝ) * (s * q) + 2 * 140 * s := by ring
      rw [h3] at h2
      rw [hsq] at h2
      exact h2
    -- `d ≥ k² − 1.99058u³ − 70k > N − 1`, contradicting `d ≤ N − 1`
    have h70k : 70 * kk ≤ 70 * (s + q + 1) := by
      apply mul_le_mul_of_nonneg_left hku (by norm_num)
    have hfinal : (N : ℝ) - 1 < (d : ℝ) := by
      have h4 : kk ^ 2 - (1.99058 : ℝ) * uu ^ 3 - 70 * kk ≤ (d : ℝ) := hdiam
      have h6 : (1.99058 : ℝ) * uu ^ 3
          ≤ (1.99058 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) + 2 * (s + q) + 1) := by
        apply mul_le_mul_of_nonneg_left huu3 (by norm_num)
      have h7 : (N : ℝ) - 1
          < kk ^ 2 - (1.99058 : ℝ) * uu ^ 3 - 70 * kk := by
        nlinarith only [hksq, h6, h70k, hs0, hq0, hs4, hq2', hq2,
          mul_nonneg (sub_nonneg.mpr hq2') hq0]
      linarith only [h4, h7]
    linarith only [hdN, hfinal]
  · -- small case: `h N ≤ 15`
    have hkle : (h N : ℝ) ≤ 15 := by exact_mod_cast (by omega : h N ≤ 15)
    have h1 : (0 : ℝ) ≤ s := hs0
    have h2 : (0 : ℝ) ≤ (0.99529 : ℝ) * q := mul_nonneg (by norm_num) hq0
    linarith only [hkle, h1, h2]

#print axioms cho_s2

end Erdos30
