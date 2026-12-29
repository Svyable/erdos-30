import Erdos30
import SingerPrimePower
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Sqrt

/-!
# Unconditional Singer to formal-conjectures Erdős #30 bridge

This separate GPL-3.0-only *optional* subpackage depends on the completely
proved Singer prime-power construction, not on any unproved Singer premise.

Upstream: xinjiegit/sidon-palomar commit
7a3e0ae77a4c83935bb146577005ef71b738f3b7
GPL-3.0-only proof adapted from d0d1/singer-theorem-lean
0c890589afc58e8955a5d7c3a609daff6447da31.
Authors: David B. Hulak, Arthur F. Ramos, Ruy J. G. B. de Queiroz.
Original mathematical construction: James Singer (1938).

Theorem source is classical. This code does not solve Erdős #30.
SPDX-License-Identifier: GPL-3.0-only
-/

namespace Erdos30

/-- A strict modular Sidon set gives a strict *integer* Sidon subset of
`[1,M]` of the same cardinality. Repeated summands are preserved. -/
theorem mod_sidon_to_interval {M : ℕ} [NeZero M]
    (D : Finset (ZMod M)) (hD : SidonResearch.IsSidon D) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 M ∧
      A.card = D.card ∧ IsSidon (A : Set ℕ) := by
  classical
  let f : ZMod M → ℕ := fun z => z.val + 1
  let A : Finset ℕ := D.image f
  have hsub : A ⊆ Finset.Icc 1 M := by
    intro n hn
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hn
    have hz := ZMod.val_lt z
    exact Finset.mem_Icc.mpr (by dsimp [f]; omega)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply ZMod.val_injective
    exact Nat.add_right_cancel hxy
  have hcard : A.card = D.card :=
    Finset.card_image_of_injective D hinj
  refine ⟨A, hsub, hcard, ?_⟩
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi₁
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj₁
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi₂
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hj₂
  have heqCast := congrArg (fun n : ℕ => (n : ZMod M)) heq
  have hsums : a + c = b + d := by
    dsimp [f] at heqCast
    simp only [Nat.cast_add, ZMod.natCast_val] at heqCast
    apply add_left_cancel (a := (2 : ZMod M))
    calc
      (2 : ZMod M) + (a + c) = (a + 1) + (c + 1) := by abel
      _ = (b + 1) + (d + 1) := heqCast
      _ = (2 : ZMod M) + (b + d) := by abel
  rcases hD ha hc hb hd hsums with h | h
  · exact Or.inl ⟨congrArg f h.1, congrArg f h.2⟩
  · exact Or.inr ⟨congrArg f h.1, congrArg f h.2⟩

/-- All prime-power Singer configurations give `q+1` points in
the canonical formal-conjectures Sidon extremum at `q²+q+1`. -/
theorem singer_card_le_h_primePower (q : ℕ) (hq : IsPrimePow q) :
    q + 1 ≤ h (q * q + q + 1) := by
  let M := q * q + q + 1
  haveI : NeZero M := ⟨by dsimp [M]; omega⟩
  obtain ⟨D, hD, hcard⟩ := SidonResearch.exists_singer_primePower q hq
  obtain ⟨A, hsub, hAcard, hA⟩ := mod_sidon_to_interval D hD
  have hpos : 0 < q + 1 := by omega
  change q + 1 ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 M)
  exact (Finset.le_maxSidonSubsetCard_iff (q + 1) hpos
    (Finset.Icc 1 M)).mpr ⟨A, hsub, hAcard.trans hcard, hA⟩

/-- Strict, nonvanishing Singer margin at every prime-power parameter `q≥2`.
Mathematically classical; still far below resolving the open upper bound. -/
theorem singer_excess_gt_third_primePower (q : ℕ)
    (hq : IsPrimePow q) (hq2 : 2 ≤ q) :
    Real.sqrt (q * q + q + 1 : ℕ) + (1 : ℝ) / 3 <
      (h (q * q + q + 1) : ℝ) := by
  have hbound := singer_card_le_h_primePower q hq
  have hboundR : (q : ℝ) + 1 ≤ (h (q * q + q + 1) : ℝ) := by
    exact_mod_cast hbound
  have hN : ((q * q + q + 1 : ℕ) : ℝ) = (q : ℝ) ^ 2 + q + 1 := by
    push_cast
    ring
  have hq2R : (2 : ℝ) ≤ q := by exact_mod_cast hq2
  have hsqrt_lt :
      Real.sqrt (q * q + q + 1 : ℕ) < (q : ℝ) + 2 / 3 := by
    rw [Real.sqrt_lt' (by positivity)]
    rw [hN]
    nlinarith
  linarith

#print axioms Erdos30.mod_sidon_to_interval
#print axioms Erdos30.singer_card_le_h_primePower
#print axioms Erdos30.singer_excess_gt_third_primePower

end Erdos30
