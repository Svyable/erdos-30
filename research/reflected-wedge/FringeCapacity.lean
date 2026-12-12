import Mathlib.Data.Int.Interval
import ReflectedWedge

namespace SidonReflection

/-- A finite family of ordinary singleton triples, with a common bound
on the span of the two neighboring centers. -/
def BoundedFringe (B : Int → Prop) (L U H : Int)
    (t : Int × Int × Int) : Prop :=
  SingletonCenter B L U t.1 t.2.1 t.2.2 ∧
  ∃ p q, B p ∧ B q ∧ p < t.1 ∧ t.1 < q ∧
    p ≠ t.2.1 ∧ p ≠ t.2.2 ∧ q ≠ t.2.1 ∧ q ≠ t.2.2 ∧ q-p ≤ H

/-- The slack map is injective on all singleton triples, not just one
representative per center. -/
theorem singleton_slack_injective {B : Int → Prop} {L U : Int}
    (hB : UniquePositiveDifferences B) (T : Finset (Int × Int × Int))
    (hT : ∀ t ∈ T, SingletonCenter B L U t.1 t.2.1 t.2.2) :
    Set.InjOn (fun t : Int × Int × Int => (U-L)-(t.2.2-t.2.1))
      (↑T : Set (Int × Int × Int)) := by
  intro ⟨x,u,v⟩ ht ⟨y,a,b⟩ hs he
  change (x,u,v) ∈ T at ht
  change (y,a,b) ∈ T at hs
  change (U-L)-(v-u) = (U-L)-(b-a) at he
  have hx₀ : SingletonCenter B L U x u v := hT (x,u,v) ht
  have hy₀ : SingletonCenter B L U y a b := hT (y,a,b) hs
  obtain ⟨_,hu,hv,_,_,huv,_,_,huniq⟩ := hx₀
  obtain ⟨hy,ha,hb,hya,hyb,hab,hyl,hyr,_⟩ := hy₀
  obtain ⟨h1,h2⟩ := hB hu hv ha hb huv hab (by omega)
  subst a
  subst b
  have hxy := huniq y hy hya hyb hyl hyr
  subst y
  rfl

/-- Exact finite capacity with an arbitrary forbidden slack mask, so the
same statement can retain actual endpoint-ownership information. -/
theorem bounded_fringe_masked_capacity {B : Int → Prop} {L U H : Int}
    (hB : UniquePositiveDifferences B) (T : Finset (Int × Int × Int))
    (F : Finset Int) (hT : ∀ t ∈ T, BoundedFringe B L U H t)
    (hmask : ∀ t ∈ T, (U-L)-(t.2.2-t.2.1) ∉ F) :
    T.card ≤ (Finset.Icc (0 : Int) (H-2) \ F).card := by
  classical
  let d : Int × Int × Int → Int := fun t => (U-L)-(t.2.2-t.2.1)
  have hi : Set.InjOn d (↑T : Set (Int × Int × Int)) :=
    singleton_slack_injective hB T (fun t ht => (hT t ht).1)
  have hsub : T.image d ⊆ Finset.Icc (0 : Int) (H-2) \ F := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hsingle,p,q,hp,hq,hpx,hxq,hpu,hpv,hqu,hqv,hH⟩ := hT t ht
    obtain ⟨hlo,hhi⟩ := singleton_fringe_slack hsingle hp hq hpx hxq hpu hpv hqu hqv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,by change (U-L)-(t.2.2-t.2.1) ≤ H-2; omega⟩,hmask t ht⟩
  calc
    T.card = (T.image d).card := (Finset.card_image_of_injOn hi).symm
    _ ≤ (Finset.Icc (0 : Int) (H-2) \ F).card := Finset.card_le_card hsub

/-- Common-band capacity, with no representative loss. -/
theorem bounded_fringe_capacity {B : Int → Prop} {L U H : Int}
    (hB : UniquePositiveDifferences B) (T : Finset (Int × Int × Int))
    (hT : ∀ t ∈ T, BoundedFringe B L U H t) :
    T.card ≤ (H-1).toNat := by
  classical
  have h := bounded_fringe_masked_capacity hB T (∅ : Finset Int) hT
    (fun _ _ => Finset.notMem_empty _)
  have he : H-2+1-0 = H-1 := by omega
  simpa only [Finset.sdiff_empty, Int.card_Icc, he] using h

#print axioms singleton_slack_injective
#print axioms bounded_fringe_masked_capacity
#print axioms bounded_fringe_capacity

end SidonReflection

namespace SidonReflection

/-- Bridge six-neighbor geometry to finite capacity without excluding
diagonal leaf coincidences. -/
theorem boundedFringe_of_six_neighbors {B : Int → Prop}
    {L U H p₁ p₂ p₃ x q₁ q₂ q₃ u v : Int}
    (h : SingletonCenter B L U x u v)
    (hp₁ : B p₁) (hp₂ : B p₂) (hp₃ : B p₃)
    (hq₁ : B q₁) (hq₂ : B q₂) (hq₃ : B q₃)
    (hp12 : p₁ < p₂) (hp23 : p₂ < p₃) (hpx : p₃ < x)
    (hxq : x < q₁) (hq12 : q₁ < q₂) (hq23 : q₂ < q₃)
    (hH : q₃-p₁ ≤ H) : BoundedFringe B L U H (x,u,v) := by
  obtain ⟨p,q,hp,hq,hpx',hxq',hpu,hpv,hqu,hqv,hs⟩ :=
    nonleaf_neighbors_of_six (u:=u) (v:=v) hp₁ hp₂ hp₃ hq₁ hq₂ hq₃
      hp12 hp23 hpx hxq hq12 hq23
  exact ⟨h,p,q,hp,hq,hpx',hxq',hpu,hpv,hqu,hqv,by omega⟩

/-- Actual endpoint-owned differences supply a justified forbidden mask,
rather than an abstract or independently chosen exclusion. -/
theorem bounded_fringe_endpoint_capacity {A B : Int → Prop} {L U H : Int}
    (hA : UniquePositiveDifferences A) (hsub : ∀ ⦃x⦄, B x → A x)
    (T : Finset (Int × Int × Int)) (F : Finset Int)
    (hT : ∀ t ∈ T, BoundedFringe B L U H t)
    (hF : ∀ s ∈ F, ∃ a b, A a ∧ A b ∧ a < b ∧
      b-a = (U-L)-s ∧ (¬ B a ∨ ¬ B b)) :
    T.card ≤ (Finset.Icc (0 : Int) (H-2) \ F).card := by
  have hB : UniquePositiveDifferences B := by
    intro a b c e ha hb hc he hab hce hd
    exact hA (hsub ha) (hsub hb) (hsub hc) (hsub he) hab hce hd
  apply bounded_fringe_masked_capacity hB T F hT
  intro t ht hmem
  obtain ⟨a,b,ha,hb,hab,hd,hout⟩ := hF _ hmem
  obtain ⟨_,hu,hv,_,_,huv,_,_,_⟩ := (hT t ht).1
  obtain ⟨he₁,he₂⟩ := hA ha hb (hsub hu) (hsub hv) hab huv (by omega)
  rcases hout with h | h
  · exact h (he₁.symm ▸ hu)
  · exact h (he₂.symm ▸ hv)

#print axioms boundedFringe_of_six_neighbors
#print axioms bounded_fringe_endpoint_capacity

end SidonReflection
