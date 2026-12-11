/-
  Erdős Problem #30 — Singer's lower bound (`erdos_30.variants.singer`).

  Statement pinned byte-exactly to `FormalConjectures/ErdosProblems/30.lean`
  (google-deepmind/formal-conjectures, main, fetched 2026-12-10):

  ```lean
  theorem erdos_30.variants.singer :
      ∀ ε > (0 : ℝ), ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ h N
  ```
  with `h N = Finset.maxSidonSubsetCard (Finset.Icc 1 N)` (from `Erdos30.lean`,
  vendored API identical to formal-conjectures).

  PROOF. Two ingredients.
  1. A Sidon set of size `p` in `{1, …, p² - 1}` for every prime `p`
     (the Bose–Chowla form of Singer's finite-field construction [Si38];
     Singer's perfect difference set gives `p + 1` points in a cyclic group
     of order `p² + p + 1`, Bose–Chowla gives `p` points in one of order
     `p² - 1` — either is more than enough for the `(1 - o(1))√N` bound).
     Let `α` be a primitive element of `GF(p²)`, i.e. a generator of the
     cyclic group `GF(p²)ˣ` of order `p² - 1`. For each `x ∈ 𝔽_p` the
     element `α + x` is nonzero (else `α ∈ 𝔽_p`, contradicting primitivity),
     so `α + x = α ^ (φ x)` for a unique exponent `φ x ∈ [0, p² - 2]`.
     The set `B = {φ x + 1 : x ∈ 𝔽_p}` has `p` elements in `[1, p² - 1]`,
     and it is Sidon: `φ a + φ c = φ b + φ d` exponentiates to
     `(α + a)(α + c) = (α + b)(α + d)`; since `{1, α}` is linearly
     independent over `𝔽_p` (again as `α ∉ 𝔽_p`), comparing coefficients
     gives `a + c = b + d` and `a * c = b * d`, whence `{a, c} = {b, d}`.
  2. Prime gaps are `o(x)` (`prime_gap_o`, in `PrimeGap.lean`): see
     `Singer.lean`, which assembles (1) with that estimate at `x = √(N+1)`
     to get `(1 - ε)√N < p ≤ h N`. This file is ingredient (1) only, kept
     separate so it compiles without the PNT import.

  This is a formalization of a classical result (Singer 1938), NOT new
  mathematics. Toolchain: leanprover/lean4:v4.35.0-rc2, Mathlib v4.35.0-rc2.
-/
import Erdos30
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter

namespace Erdos30

/-- Bose–Chowla / Singer construction: for every prime `p` there is a Sidon
set of size `p` inside `{1, …, p ^ 2 - 1}`. -/
theorem exists_sidon_card_prime {p : ℕ} (hp : p.Prime) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (p ^ 2 - 1) ∧ B.card = p ∧
      IsSidon (B : Set ℕ) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  -- `α` is a primitive element of `GF(p²)`.
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  set α : GaloisField p 2 := (g : GaloisField p 2) with hαdef
  have hα0 : α ≠ 0 := Units.ne_zero g
  have horder : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card p 2 (by norm_num)]
  have hpp : 2 * p ≤ p ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right p hp2
  have hm_pos : 0 < p ^ 2 - 1 := by omega
  -- Primitivity: `α` is not in the prime subfield `𝔽_p`.
  have hα_not_mem : α ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) := by
    rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hc
      exact hα0 hc.symm
    have hpow : α ^ (p - 1) = 1 := by
      rw [← hc, ← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one]
    have hdvd : orderOf g ∣ p - 1 := by
      apply orderOf_dvd_of_pow_eq_one
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hpow
    rw [horder] at hdvd
    have hle : p ^ 2 - 1 ≤ p - 1 := Nat.le_of_dvd (by omega) hdvd
    omega
  -- `{1, α}` is linearly independent over `𝔽_p`, in the form we need.
  have key : ∀ a b : ZMod p,
      algebraMap (ZMod p) (GaloisField p 2) a * α =
        algebraMap (ZMod p) (GaloisField p 2) b → a = 0 ∧ b = 0 := by
    intro a b hab
    by_cases ha : a = 0
    · subst ha
      simp only [map_zero, zero_mul] at hab
      exact ⟨rfl, FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p 2)
        (by simpa using hab.symm)⟩
    · exfalso
      apply hα_not_mem
      refine ⟨b / a, ?_⟩
      rw [map_div₀, div_eq_iff (by
        exact fun h => ha ((FaithfulSMul.algebraMap_injective (ZMod p)
          (GaloisField p 2)) (by simpa using h))), mul_comm]
      exact hab.symm
  -- Discrete logarithms: `α ^ (φ x) = α + x` with `φ x < p ^ 2 - 1`.
  have hex : ∀ x : ZMod p, ∃ k : ℕ, g ^ k =
      Units.mk0 (α + algebraMap (ZMod p) (GaloisField p 2) x)
        (by
          intro hzero
          apply hα_not_mem
          exact ⟨-x, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hzero).symm⟩) := by
    intro x
    exact (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg _))
  choose k hk using hex
  set φ : ZMod p → ℕ := fun x => k x % (p ^ 2 - 1) with hφdef
  have hφ_lt : ∀ x, φ x < p ^ 2 - 1 := fun x => Nat.mod_lt _ hm_pos
  have hφ_pow : ∀ x, α ^ (φ x) =
      α + algebraMap (ZMod p) (GaloisField p 2) x := by
    intro x
    have h1 : g ^ (φ x) = g ^ (k x) := by
      rw [hφdef]
      simp only
      rw [← horder]
      exact pow_mod_orderOf g (k x)
    have h2 := congrArg (fun u : (GaloisField p 2)ˣ => (u : GaloisField p 2))
      (h1.trans (hk x))
    simpa [Units.val_pow_eq_pow_val] using h2
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h : α + algebraMap (ZMod p) (GaloisField p 2) x =
        α + algebraMap (ZMod p) (GaloisField p 2) y := by
      rw [← hφ_pow x, ← hφ_pow y, hxy]
    have h' := add_left_cancel h
    exact FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p 2) h'
  refine ⟨Finset.univ.image (fun x => φ x + 1), ?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by omega, by have := hφ_lt x; omega⟩
  · rw [Finset.card_image_of_injOn
      (fun x _ y _ hxy => hφ_inj (by omega : φ x = φ y)),
      Finset.card_univ, ZMod.card p]
  · -- Sidon property.
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, rfl⟩ := hi₁
    obtain ⟨b, rfl⟩ := hj₁
    obtain ⟨c, rfl⟩ := hi₂
    obtain ⟨d, rfl⟩ := hj₂
    have hexp_eq : φ a + φ c = φ b + φ d := by omega
    have hmul : (α + algebraMap (ZMod p) (GaloisField p 2) a) *
          (α + algebraMap (ZMod p) (GaloisField p 2) c) =
        (α + algebraMap (ZMod p) (GaloisField p 2) b) *
          (α + algebraMap (ZMod p) (GaloisField p 2) d) := by
      rw [← hφ_pow a, ← hφ_pow c, ← hφ_pow b, ← hφ_pow d,
        ← pow_add, ← pow_add, hexp_eq]
    -- Compare coefficients of `α` and `1` over `𝔽_p`.
    have hcoeff : algebraMap (ZMod p) (GaloisField p 2) ((a + c) - (b + d)) * α =
        algebraMap (ZMod p) (GaloisField p 2) (b * d - a * c) := by
      push_cast
      linear_combination hmul
    obtain ⟨hsum', hprod'⟩ := key _ _ hcoeff
    have hsum_ac : a + c = b + d := by
      have := sub_eq_zero.mp hsum'
      exact this
    have hprod_ac : a * c = b * d := by
      have := sub_eq_zero.mp hprod'
      exact this.symm
    -- `{a, c} = {b, d}` from equal sum and product.
    have hfactor : (a - b) * (a - d) = 0 := by
      linear_combination a * hsum_ac - hprod_ac
    rcases mul_eq_zero.mp hfactor with hab | had
    · left
      have : a = b := sub_eq_zero.mp hab
      subst this
      have : c = d := by
        have := hsum_ac
        exact add_left_cancel this
      subst this
      exact ⟨rfl, rfl⟩
    · right
      have : a = d := sub_eq_zero.mp had
      subst this
      have : c = b := by
        have := hsum_ac
        rw [add_comm] at this
        exact add_right_cancel this
      subst this
      exact ⟨rfl, rfl⟩

#print axioms Erdos30.exists_sidon_card_prime

end Erdos30
