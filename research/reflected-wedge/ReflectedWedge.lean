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

end SidonReflection
