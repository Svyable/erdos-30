import Erdos30
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# Cyclic holes shorten modular Sidon sets

An arbitrary Sidon subset A of ZMod m of size k with m > k(k-1)
has a cyclic gap of at least k. Rotate into the complementary interval
to realize k distinct ordinary integers in [1, m-k+1].

This is a finite combinatorial bridge; it does not use Singer/Bose.
-/
namespace Erdos30

open Finset

/-- A translated k-element subset of ZMod m avoids its first k-1 residues
when m exceeds the elementary incidence count k(k-1). -/
theorem exists_cyclic_hole {m k : ℕ} [NeZero m] (A : Finset (ZMod m))
    (hcap : A.card * (k - 1) < m) :
    ∃ u : ZMod m, ∀ a ∈ A, k - 1 ≤ (a + u).val := by
  classical
  let P : Finset (ZMod m × ℕ) := A.product (Finset.range (k - 1))
  let bad : Finset (ZMod m) := P.image (fun z => (z.2 : ZMod m) - z.1)
  have hbad : bad.card ≤ A.card * (k - 1) := by
    calc
      bad.card ≤ P.card := Finset.card_image_le
      _ = A.card * (k - 1) := by simp [P]
  have hex : ∃ u : ZMod m, u ∉ bad := by
    by_contra hn
    push Not at hn
    have hsub : (Finset.univ : Finset (ZMod m)) ⊆ bad := by
      intro u _
      exact hn u
    have hle := Finset.card_le_card hsub
    have hcu : (Finset.univ : Finset (ZMod m)).card = m := by simp
    omega
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, ?_⟩
  intro a ha
  by_contra hn
  have ht : (a + u).val < k - 1 := Nat.lt_of_not_ge hn
  have hmem : (a + u).val ∈ Finset.range (k - 1) := Finset.mem_range.mpr ht
  have hbad_mem : u ∈ bad := by
    apply Finset.mem_image.mpr
    refine ⟨(a, (a + u).val), Finset.mem_product.mpr ⟨ha, hmem⟩, ?_⟩
    change ((a + u).val : ZMod m) - a = u
    rw [ZMod.natCast_zmod_val]
    abel
  exact hu hbad_mem

/-- The cyclic hole bridges modular Sidon arithmetic to an *ordinary*
Sidon set on an interval shorter than the group order by k-1. -/
theorem modular_sidon_short_interval {m k : ℕ} [NeZero m]
    (A : Finset (ZMod m))
    (hSidon : IsSidon (A : Set (ZMod m)))
    (hk : A.card = k)
    (hkpos : 1 ≤ k)
    (hkm : k ≤ m)
    (hcap : k * (k - 1) < m) :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (m - k + 1) ∧
      B.card = k ∧ IsSidon (B : Set ℕ) := by
  classical
  obtain ⟨u, hu⟩ := exists_cyclic_hole A (by simpa [hk] using hcap)
  let f : ZMod m → ℕ := fun a => (a + u).val - (k - 1) + 1
  have hf_bnd : ∀ a ∈ A, 1 ≤ f a ∧ f a ≤ m - k + 1 := by
    intro a ha
    have hlo := hu a ha
    have hhi := ZMod.val_lt (a + u)
    dsimp [f]
    omega
  have hf_inj : Set.InjOn f (A : Set (ZMod m)) := by
    intro a ha b hb hab
    have hla := hu a ha
    have hlb := hu b hb
    have hval : (a + u).val = (b + u).val := by
      dsimp [f] at hab
      omega
    apply add_right_cancel (b := u)
    exact (ZMod.val_injective m) hval
  refine ⟨A.image f, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_Icc.mpr (hf_bnd a ha)
  · exact (Finset.card_image_of_injOn hf_inj).trans hk
  · intro i hi j hj c hc d hd heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
    have hsumvals : (a + u).val + (x + u).val =
        (b + u).val + (y + u).val := by
      have hla := hu a ha
      have hlb := hu b hb
      have hlx := hu x hx
      have hly := hu y hy
      dsimp [f] at heq
      omega
    have hmods : (a + u) + (x + u) = (b + u) + (y + u) := by
      have hc := congrArg (fun z : ℕ => (z : ZMod m)) hsumvals
      simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using hc
    have hsum : a + x = b + y := by
      have hrew : a + x + (u + u) = b + y + (u + u) := by
        calc
          a + x + (u + u) = (a + u) + (x + u) := by abel
          _ = (b + u) + (y + u) := hmods
          _ = b + y + (u + u) := by abel
      exact add_right_cancel hrew
    rcases hSidon a ha b hb x hx y hy hsum with h | h
    · exact Or.inl ⟨congrArg f h.1, congrArg f h.2⟩
    · exact Or.inr ⟨congrArg f h.1, congrArg f h.2⟩

#print axioms Erdos30.exists_cyclic_hole
#print axioms Erdos30.modular_sidon_short_interval

end Erdos30
