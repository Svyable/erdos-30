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

/-- A displacement-graph edge is realized by two starts in one ledger. -/
def RectEdge (B S : Int → Prop) (d e : Int) : Prop :=
  0 < e ∧ ∃ s, HasWedge B S d s ∧ HasWedge B S d (s + e)

/-- The two-start map to its displacement is an exact bijection, presented
as existence and uniqueness of the starting slot, with no finiteness
or saturation hypotheses. -/
theorem edge_iff_unique_start {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {d e : Int} :
    RectEdge B S d e ↔
      0 < e ∧ ∃ s, HasWedge B S d s ∧ HasWedge B S d (s + e) ∧
        ∀ t, HasWedge B S d t → HasWedge B S d (t + e) → t = s := by
  constructor
  · rintro ⟨he, s, hs, hse⟩
    exact ⟨he, s, hs, hse, fun t ht hte =>
      rectangle_start_unique hB he ht hte hs hse⟩
  · rintro ⟨he, s, hs, hse, _⟩
    exact ⟨he, s, hs, hse⟩

theorem edge_symm {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {d e : Int} (h : RectEdge B S d e) : RectEdge B S e d := by
  obtain ⟨he, s, hs, hse⟩ := h
  have hcopy := hs
  obtain ⟨_, _, x, u, v, _, _, _, _, _, huv, hxu, hxv⟩ := hcopy
  have hd : 0 < d := by omega
  obtain ⟨_, h₁, h₂⟩ := rectangle_transpose hB he hs hse
  exact ⟨hd, s, h₁, h₂⟩

theorem edge_irrefl {B S : Int → Prop} (hB : UniquePositiveDifferences B)
    {d : Int} : ¬ RectEdge B S d d := by
  rintro ⟨hd, s, hs, hsd⟩
  exact (rectangle_transpose hB hd hs hsd).1 rfl

/-- Each neighbor consumes its own actual middle difference, lies below
the residual width, and avoids every endpoint-owned difference. -/
theorem edge_masked_capacity {A B S : Int → Prop} (hA : UniquePositiveDifferences A)
    (hsub : ∀ ⦃x⦄, B x → A x) {L U d e : Int}
    (hS : ∀ x, S x → L ≤ x ∧ x ≤ U) (h : RectEdge B S d e) :
    d + e ≤ U - L ∧ d ≠ e ∧
      (∃ a b, B a ∧ B b ∧ a < b ∧ b-a=e) ∧
      (∀ a b, A a → A b → a < b → b-a=e → B a ∧ B b) := by
  have hB : UniquePositiveDifferences B := by
    intro a b c f ha hb hc hf hab hcf heq
    exact hA (hsub ha) (hsub hb) (hsub hc) (hsub hf) hab hcf heq
  obtain ⟨he, s, hs, hse⟩ := h
  have hL := (hS s hs.1).1
  have hU := (hS (s+e+d) hse.2.1).2
  obtain ⟨hne, hw, _⟩ := rectangle_transpose hB he hs hse
  obtain ⟨_, _, x, u, v, _, hu, hv, _, _, huv, hxu, hxv⟩ := hw
  have hd : v-u=e := by omega
  refine ⟨by omega, hne, ⟨u,v,hu,hv,huv,hd⟩, ?_⟩
  intro a b ha hb hab heq
  obtain ⟨h₁,h₂⟩ := hA ha hb (hsub hu) (hsub hv) hab huv (by omega)
  exact ⟨h₁.symm ▸ hu, h₂.symm ▸ hv⟩

#print axioms edge_iff_unique_start
#print axioms edge_symm
#print axioms edge_irrefl
#print axioms edge_masked_capacity

/-- Any two aligned independent edges of a reflected interval graph force
the other two edges of a rectangle. This uses actual interval geometry,
not just the abstract displacement graph. -/
theorem interval_aligned_edges {B S : Int → Prop} {L U x z u v : Int}
    (hS : ∀ t, S t ↔ L ≤ t ∧ t ≤ U)
    (hx : B x) (hz : B z) (hu : B u) (hv : B v)
    (hxz : x < z) (huv : u < v)
    (hxu : x ≠ u) (hxv : x ≠ v) (hzu : z ≠ u) (hzv : z ≠ v)
    (h₁ : S (x+u)) (h₂ : S (z+v)) :
    RectEdge B S (v-u) (z-x) := by
  have hlo := ((hS _).1 h₁).1
  have hhi := ((hS _).1 h₂).2
  have h₃ : S (x+v) := (hS _).2 ⟨by omega, by omega⟩
  have h₄ : S (z+u) := (hS _).2 ⟨by omega, by omega⟩
  refine ⟨by omega, x+u, ?_, ?_⟩
  · refine ⟨h₁, ?_, x,u,v,hx,hu,hv,hxu,hxv,huv,rfl,by omega⟩
    have he : x+u+(v-u)=x+v := by omega
    rw [he]
    exact h₃
  · refine ⟨?_, ?_, z,u,v,hz,hu,hv,hzu,hzv,huv,by omega,by omega⟩
    · have he : x+u+(z-x)=z+u := by omega
      rw [he]
      exact h₄
    · have he : x+u+(z-x)+(v-u)=z+v := by omega
      rw [he]
      exact h₂

/-- An intermediate middle mark splits a wedge into two smaller wedges.
The original center must not coincide with the intermediate mark. -/
theorem interval_wedge_split {B S : Int → Prop} {L U x u y v : Int}
    (hS : ∀ t, S t ↔ L ≤ t ∧ t ≤ U)
    (hx : B x) (hu : B u) (hy : B y) (hv : B v)
    (huy : u < y) (hyv : y < v)
    (hxu : x ≠ u) (hxy : x ≠ y) (hxv : x ≠ v)
    (h₁ : S (x+u)) (h₂ : S (x+v)) :
    HasWedge B S (y-u) (x+u) ∧ HasWedge B S (v-y) (x+y) := by
  have hlo := ((hS _).1 h₁).1
  have hhi := ((hS _).1 h₂).2
  have hm : S (x+y) := (hS _).2 ⟨by omega, by omega⟩
  constructor
  · refine ⟨h₁, ?_, x,u,y,hx,hu,hy,hxu,hxy,huy,rfl,by omega⟩
    have he : x+u+(y-u)=x+y := by omega
    rw [he]
    exact hm
  · refine ⟨hm, ?_, x,y,v,hx,hy,hv,hxy,hxv,hyv,rfl,by omega⟩
    have he : x+y+(v-y)=x+v := by omega
    rw [he]
    exact h₂

#print axioms interval_aligned_edges
#print axioms interval_wedge_split

end SidonReflection

namespace SidonReflection

/-- Singleton ownership with the same loop exclusion as HasWedge. -/
def SingletonCenter (B : Int → Prop) (L U x u v : Int) : Prop :=
  B x ∧ B u ∧ B v ∧ x ≠ u ∧ x ≠ v ∧ u < v ∧
  L ≤ x+u ∧ x+v ≤ U ∧
  ∀ z, B z → z ≠ u → z ≠ v → L ≤ z+u → z+v ≤ U → z = x

/-- Two singleton wedges at different centers are strictly antitone in
both leaf coordinates, unless a cross-center is an excluded diagonal. -/
theorem singleton_center_antitone {B : Int → Prop} {L U x y u v a b : Int}
    (hx : SingletonCenter B L U x u v)
    (hy : SingletonCenter B L U y a b) (hxy : x < y)
    (hya : y ≠ u) (hyb : y ≠ v) (hxa : x ≠ a) (hxb : x ≠ b) :
    a < u ∧ b < v := by
  obtain ⟨hxB, _, _, _, _, _, hxL, hxU, hxUnique⟩ := hx
  obtain ⟨hyB, _, _, _, _, _, hyL, hyU, hyUnique⟩ := hy
  have hleft : x+a < L := by
    by_cases hn : x+a < L
    · exact hn
    · have h := hyUnique x hxB hxa hxb (by omega) (by omega)
      omega
  have hright : U < y+v := by
    by_cases hn : U < y+v
    · exact hn
    · have h := hxUnique y hyB hya hyb (by omega) (by omega)
      omega
  exact ⟨by omega, by omega⟩

/-- Overlapping singleton leaf intervals force a multi-wedge rectangle
at their intersection. This charges singleton overlap to an actual
positive center difference and a positive leaf difference. -/
theorem singleton_overlap_rectangle {B S : Int → Prop} {L U x y u v a b : Int}
    (hS : ∀ t, S t ↔ L ≤ t ∧ t ≤ U)
    (hx : SingletonCenter B L U x u v)
    (hy : SingletonCenter B L U y a b) (hxy : x < y)
    (hyu : y ≠ u) (hyv : y ≠ v) (hxa : x ≠ a) (hxb : x ≠ b)
    (hoverlap : u < b) :
    RectEdge B S (b-u) (y-x) := by
  obtain ⟨hau, hbv⟩ := singleton_center_antitone hx hy hxy hyu hyv hxa hxb
  obtain ⟨hxB, huB, _, hxu, _, _, hxL, hxU, _⟩ := hx
  obtain ⟨hyB, _, hbB, _, hyb, _, hyL, hyU, _⟩ := hy
  have h1 : S (x+u) := (hS _).2 ⟨hxL, by omega⟩
  have h2 : S (y+b) := (hS _).2 ⟨by omega, hyU⟩
  exact interval_aligned_edges hS hxB hyB huB hbB hxy hoverlap
    hxu hxb hyu hyb h1 h2

/-- If the entire wedge ledger has a unique start, its exhibited pair has
singleton center ownership, with exactly the original diagonal exclusion. -/
theorem singleton_center_of_unique_start {B S : Int → Prop} {L U x u v : Int}
    (hS : ∀ t, S t ↔ L ≤ t ∧ t ≤ U)
    (hx : B x) (hu : B u) (hv : B v) (hxu : x ≠ u) (hxv : x ≠ v)
    (huv : u < v) (hl : L ≤ x+u) (hr : x+v ≤ U)
    (hunique : ∀ s, HasWedge B S (v-u) s → s = x+u) :
    SingletonCenter B L U x u v := by
  refine ⟨hx,hu,hv,hxu,hxv,huv,hl,hr,?_⟩
  intro z hz hzu hzv hzl hzr
  have hw : HasWedge B S (v-u) (z+u) := by
    refine ⟨(hS _).2 ⟨hzl,by omega⟩, (hS _).2 ⟨by omega,by omega⟩,
      z,u,v,hz,hu,hv,hzu,hzv,huv,rfl,by omega⟩
  have he := hunique _ hw
  omega

#print axioms singleton_center_antitone
#print axioms singleton_overlap_rectangle
#print axioms singleton_center_of_unique_start

end SidonReflection

namespace SidonReflection

/-- The whole singleton ledger at a center is confined to two fringes.
Diagonal exceptions are explicitly excluded. -/
theorem singleton_fringe_bounds {B : Int → Prop} {L U p x q u v : Int}
    (h : SingletonCenter B L U x u v)
    (hp : B p) (hq : B q) (hpx : p < x) (hxq : x < q)
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) :
    L-x ≤ u ∧ u < L-p ∧ U-q < v ∧ v ≤ U-x := by
  obtain ⟨_, _, _, _, _, _, hl, hr, huniq⟩ := h
  have hleft : p+u < L := by
    by_cases ht : p+u < L
    · exact ht
    · have he := huniq p hp hpu hpv (by omega) (by omega)
      omega
  have hright : U < q+v := by
    by_cases ht : U < q+v
    · exact ht
    · have he := huniq q hq hqu hqv (by omega) (by omega)
      omega
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- Conversely, with no other marks between the neighbors, the fringe
conditions certify singleton ownership (even allowing no diagonal exclusions
for the competing centers). -/
theorem singleton_of_fringe_bounds {B : Int → Prop} {L U p x q u v : Int}
    (hx : B x) (hu : B u) (hv : B v)
    (hxu : x ≠ u) (hxv : x ≠ v) (huv : u < v)
    (hgap : ∀ z, B z → z ≠ x → z ≤ p ∨ q ≤ z)
    (hlu : L-x ≤ u) (hpu : u < L-p)
    (hqv : U-q < v) (hvu : v ≤ U-x) :
    SingletonCenter B L U x u v := by
  refine ⟨hx,hu,hv,hxu,hxv,huv,by omega,by omega,?_⟩
  intro z hz _ _ hzl hzr
  by_cases he : z = x
  · exact he
  · rcases hgap z hz he with h | h <;> omega

/-- All ordinary singleton pairs at a center spend a globally owned
difference in a single high-displacement band. -/
theorem singleton_fringe_slack {B : Int → Prop} {L U p x q u v : Int}
    (h : SingletonCenter B L U x u v)
    (hp : B p) (hq : B q) (hpx : p < x) (hxq : x < q)
    (hpu : p ≠ u) (hpv : p ≠ v) (hqu : q ≠ u) (hqv : q ≠ v) :
    0 ≤ (U-L)-(v-u) ∧ (U-L)-(v-u) ≤ q-p-2 := by
  obtain ⟨h1,h2,h3,h4⟩ := singleton_fringe_bounds h hp hq hpx hxq hpu hpv hqu hqv
  exact ⟨by omega,by omega⟩

/-- Fringes of different ordered centers do not reuse either leaf coordinate
when their chosen neighboring marks bracket the centers correctly. -/
theorem ordered_fringe_coordinates {L U p x q p' y q' u v a b : Int}
    (hxp : x ≤ p') (hqy : q ≤ y)
    (hx : L-x ≤ u ∧ u < L-p ∧ U-q < v ∧ v ≤ U-x)
    (hy : L-y ≤ a ∧ a < L-p' ∧ U-q' < b ∧ b ≤ U-y) :
    a < u ∧ b < v := by
  omega

#print axioms singleton_fringe_bounds
#print axioms singleton_of_fringe_bounds
#print axioms singleton_fringe_slack
#print axioms ordered_fringe_coordinates

end SidonReflection

namespace SidonReflection

/-- Three distinct candidates suffice to avoid both diagonal leaves. -/
theorem choose_nonleaf_from_three {a b c u v : Int} (hab : a < b) (hbc : b < c) :
    ∃ z, (z = a ∨ z = b ∨ z = c) ∧ z ≠ u ∧ z ≠ v := by
  by_cases hau : a = u
  · by_cases hbv : b = v
    · exact ⟨c,Or.inr (Or.inr rfl),by omega,by omega⟩
    · exact ⟨b,Or.inr (Or.inl rfl),by omega,hbv⟩
  · by_cases hav : a = v
    · by_cases hbu : b = u
      · exact ⟨c,Or.inr (Or.inr rfl),by omega,by omega⟩
      · exact ⟨b,Or.inr (Or.inl rfl),hbu,by omega⟩
    · exact ⟨a,Or.inl rfl,hau,hav⟩

/-- Select valid neighboring centers even when one or two adjacent marks
are the leaves of the wedge. The outer six-neighbor span controls slack. -/
theorem nonleaf_neighbors_of_six {B : Int → Prop} {p₁ p₂ p₃ x q₁ q₂ q₃ u v : Int}
    (hp₁ : B p₁) (hp₂ : B p₂) (hp₃ : B p₃)
    (hq₁ : B q₁) (hq₂ : B q₂) (hq₃ : B q₃)
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hpx : p₃ < x)
    (hxq : x < q₁) (hq12 : q₁ < q₂) (hq23 : q₂ < q₃) :
    ∃ p q, B p ∧ B q ∧ p < x ∧ x < q ∧
      p ≠ u ∧ p ≠ v ∧ q ≠ u ∧ q ≠ v ∧ q-p ≤ q₃-p₁ := by
  obtain ⟨p,hp,hpu,hpv⟩ := choose_nonleaf_from_three (u:=u) (v:=v) hp12 hp23
  obtain ⟨q,hq,hqu,hqv⟩ := choose_nonleaf_from_three (u:=u) (v:=v) hq12 hq23
  have hpB : B p := by rcases hp with h | h | h <;> subst p <;> assumption
  have hqB : B q := by rcases hq with h | h | h <;> subst q <;> assumption
  have hpL : p₁ ≤ p := by rcases hp with h | h | h <;> omega
  have hpR : p < x := by rcases hp with h | h | h <;> omega
  have hqL : x < q := by rcases hq with h | h | h <;> omega
  have hqR : q ≤ q₃ := by rcases hq with h | h | h <;> omega
  exact ⟨p,q,hpB,hqB,hpR,hqL,hpu,hpv,hqu,hqv,by omega⟩

/-- No diagonal exception for any singleton with three marks on each side. -/
theorem singleton_six_neighbor_slack {B : Int → Prop} {L U p₁ p₂ p₃ x q₁ q₂ q₃ u v : Int}
    (h : SingletonCenter B L U x u v)
    (hp₁ : B p₁) (hp₂ : B p₂) (hp₃ : B p₃)
    (hq₁ : B q₁) (hq₂ : B q₂) (hq₃ : B q₃)
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hpx : p₃ < x)
    (hxq : x < q₁) (hq12 : q₁ < q₂) (hq23 : q₂ < q₃) :
    0 ≤ (U-L)-(v-u) ∧ (U-L)-(v-u) ≤ q₃-p₁-2 := by
  obtain ⟨p,q,hp,hq,hpx',hxq',hpu,hpv,hqu,hqv,hs⟩ :=
    nonleaf_neighbors_of_six (u:=u) (v:=v) hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
      hp12 hp23 hpx hxq hq12 hq23
  obtain ⟨hlo,hhi⟩ := singleton_fringe_slack h hp hq hpx' hxq' hpu hpv hqu hqv
  exact ⟨hlo,by omega⟩

#print axioms choose_nonleaf_from_three
#print axioms nonleaf_neighbors_of_six
#print axioms singleton_six_neighbor_slack

end SidonReflection
