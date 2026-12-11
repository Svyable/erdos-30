module

import Lean

/-! # A shared middle mark spends its sum-slot separation as a difference -/

public section

namespace SidonReflection

/-- A positive difference has at most one oriented pair of owners. -/
def UniquePositiveDifferences (A : Int → Prop) : Prop :=
  ∀ ⦃a b c e : Int⦄, A a → A b → A c → A e →
    a < b → c < e → b - a = e - c → a = c ∧ b = e

/-- Two selected sums at displacement `d`, with a common middle mark. -/
def HasWedge (B S : Int → Prop) (d s : Int) : Prop :=
  S s ∧ S (s + d) ∧
  ∃ (x u v : Int), B x ∧ B u ∧ B v ∧ x ≠ u ∧ x ≠ v ∧
    u < v ∧ x + u = s ∧ x + v = s + d

/-- Every wedge at a fixed displacement uses the same short pair.
The remaining degree of freedom is exactly a translated middle mark. -/
theorem wedge_iff_of_pair {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {u v d s : Int} (hu : B u) (hv : B v) (huv : u < v)
    (hd : v - u = d) :
    HasWedge B S d s ↔
      S s ∧ S (s + d) ∧ B (s - u) ∧ s - u ≠ u ∧ s - u ≠ v := by
  constructor
  · rintro ⟨hs, hsd, x, a, b, hx, ha, hb, hxa, hxb, hab, hsum, hsum'⟩
    have heq : b - a = v - u := by omega
    obtain ⟨haeq, hbeq⟩ := hB ha hb hu hv hab huv heq
    subst a
    subst b
    have hxs : s - u = x := by omega
    exact ⟨hs, hsd, by simpa only [hxs] using hx,
      by simpa only [hxs] using hxa, by simpa only [hxs] using hxb⟩
  · rintro ⟨hs, hsd, hx, hxu, hxv⟩
    exact ⟨hs, hsd, s - u, u, v, hx, hu, hv, hxu, hxv, huv, by omega, by omega⟩

/-- An endpoint pair already owning a difference prohibits a middle wedge
at the same displacement. Only one end of the pair need be excluded. -/
theorem endpoint_gap_blocks_wedge {A B S : Int → Prop}
    (hA : UniquePositiveDifferences A) (hsub : ∀ ⦃x⦄, B x → A x)
    {a b d s : Int} (ha : A a) (hb : A b) (hab : a < b)
    (hd : b - a = d) (hna : ¬ B a) : ¬ HasWedge B S d s := by
  rintro ⟨_, _, x, u, v, _, hu, hv, _, _, huv, hs, hs'⟩
  have heq : v - u = b - a := by omega
  obtain ⟨he, _⟩ := hA (hsub hu) (hsub hv) ha hb huv hab heq
  exact hna (he ▸ hu)

/-- The possible starting slots of wedges at one displacement are themselves
Sidon in the positive-difference formulation. -/
theorem wedge_starts_sidon {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {u v d : Int} (hu : B u) (hv : B v) (huv : u < v) (hd : v - u = d) :
    UniquePositiveDifferences (HasWedge B S d) := by
  intro a b c e ha hb hc he hab hce heq
  have ha' := ((wedge_iff_of_pair hB hu hv huv hd).1 ha).2.2.1
  have hb' := ((wedge_iff_of_pair hB hu hv huv hd).1 hb).2.2.1
  have hc' := ((wedge_iff_of_pair hB hu hv huv hd).1 hc).2.2.1
  have he' := ((wedge_iff_of_pair hB hu hv huv hd).1 he).2.2.1
  obtain ⟨hl, hr⟩ := hB ha' hb' hc' he' (by omega) (by omega) (by omega)
  exact ⟨by omega, by omega⟩

#print axioms wedge_iff_of_pair
#print axioms endpoint_gap_blocks_wedge
#print axioms wedge_starts_sidon

/-- A rectangle of sum slots couples two displacement ledgers. Its two
positive displacements cannot coincide, and transposing its sides gives
wedges at the other displacement. -/
theorem rectangle_transpose {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {d e s : Int} (he : 0 < e)
    (h₁ : HasWedge B S d s) (h₂ : HasWedge B S d (s + e)) :
    d ≠ e ∧ HasWedge B S e s ∧ HasWedge B S e (s + d) := by
  obtain ⟨hs, hsd, x, u, v, hx, hu, hv, hxu, hxv, huv, hxuS, hxvS⟩ := h₁
  obtain ⟨hse, hsed, z, a, b, hz, ha, hb, hza, hzb, hab, hzaS, hzbS⟩ := h₂
  have hd : v - u = b - a := by omega
  obtain ⟨hua, hvb⟩ := hB hu hv ha hb huv hab hd
  subst a
  subst b
  have hxz : x < z := by omega
  constructor
  · intro hde
    have heq : v - u = z - x := by omega
    obtain ⟨hux, _⟩ := hB hu hv hx hz huv hxz heq
    exact hxu hux.symm
  constructor
  · exact ⟨hs, hse, u, x, z, hu, hx, hz, Ne.symm hxu, Ne.symm hza,
      hxz, by omega, by omega⟩
  · refine ⟨hsd, ?_, v, x, z, hv, hx, hz, Ne.symm hxv, Ne.symm hzb,
      hxz, by omega, by omega⟩
    have hswap : s + d + e = s + e + d := by omega
    rw [hswap]
    exact hsed

/-- Two fixed positive displacements determine at most one starting slot
for a rectangle. Both pairs of middle owners are fixed by Sidon uniqueness. -/
theorem rectangle_start_unique {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {d e s t : Int} (he : 0 < e)
    (hs : HasWedge B S d s) (hse : HasWedge B S d (s + e))
    (ht : HasWedge B S d t) (hte : HasWedge B S d (t + e)) : s = t := by
  have hcopy := hs
  obtain ⟨_, _, x, u, v, _, hu, hv, _, _, huv, hxu, hxv⟩ := hcopy
  have hd : v - u = d := by omega
  have h₁ := ((wedge_iff_of_pair hB hu hv huv hd).1 hs).2.2.1
  have h₂ := ((wedge_iff_of_pair hB hu hv huv hd).1 hse).2.2.1
  have h₃ := ((wedge_iff_of_pair hB hu hv huv hd).1 ht).2.2.1
  have h₄ := ((wedge_iff_of_pair hB hu hv huv hd).1 hte).2.2.1
  obtain ⟨hl, _⟩ := hB h₁ h₂ h₃ h₄ (by omega) (by omega) (by omega)
  omega

#print axioms rectangle_transpose
#print axioms rectangle_start_unique

end SidonReflection
