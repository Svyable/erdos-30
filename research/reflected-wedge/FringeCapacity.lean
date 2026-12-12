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


namespace SidonReflection

/-- A singleton displacement cannot also have a rectangle ledger entry. -/
theorem singleton_blocks_rectangle {B S : Int → Prop} {L U x u v e : Int}
    (hB : UniquePositiveDifferences B)
    (hS : ∀ s, S s ↔ L ≤ s ∧ s ≤ U)
    (h : SingletonCenter B L U x u v) :
    ¬ RectEdge B S (v-u) e := by
  obtain ⟨_,hu,hv,_,_,huv,_,_,huniq⟩ := h
  have hstart : ∀ s, HasWedge B S (v-u) s → s = x+u := by
    intro s hs
    obtain ⟨hs₁,hs₂,hz,hzu,hzv⟩ :=
      (wedge_iff_of_pair hB hu hv huv rfl).1 hs
    have hl := ((hS s).1 hs₁).1
    have hr := ((hS (s+(v-u))).1 hs₂).2
    have he := huniq (s-u) hz hzu hzv (by omega) (by omega)
    omega
  rintro ⟨he,s,hs,hs'⟩
  have h₁ := hstart s hs
  have h₂ := hstart (s+e) hs'
  omega

/-- Singleton triples and rectangle-bearing slack slots share one
finite, endpoint-masked band. Each singleton spends one distinct slot;
each specified rectangle slot spends one more. No count of rectangles
per slot, and no asymptotic profile assumption, is required. -/
theorem bounded_fringe_joint_capacity {A B S : Int → Prop} {L U H : Int}
    (hA : UniquePositiveDifferences A) (hsub : ∀ ⦃x⦄, B x → A x)
    (hS : ∀ s, S s ↔ L ≤ s ∧ s ≤ U)
    (T : Finset (Int × Int × Int)) (F R : Finset Int)
    (hT : ∀ t ∈ T, BoundedFringe B L U H t)
    (hF : ∀ s ∈ F, ∃ a b, A a ∧ A b ∧ a < b ∧
      b-a = (U-L)-s ∧ (¬ B a ∨ ¬ B b))
    (hR : ∀ r ∈ R, ∃ e, RectEdge B S ((U-L)-r) e)
    (hRsub : R ⊆ Finset.Icc (0 : Int) (H-2) \ F) :
    T.card + R.card ≤ (Finset.Icc (0 : Int) (H-2) \ F).card := by
  classical
  let d : Int × Int × Int → Int := fun t => (U-L)-(t.2.2-t.2.1)
  let K := Finset.Icc (0 : Int) (H-2) \ F
  have hB : UniquePositiveDifferences B := by
    intro a b c e ha hb hc he hab hce hd
    exact hA (hsub ha) (hsub hb) (hsub hc) (hsub he) hab hce hd
  have hi : Set.InjOn d (↑T : Set (Int × Int × Int)) :=
    singleton_slack_injective hB T (fun t ht => (hT t ht).1)
  have hdis : T.image d ⊆ K \ R := by
    intro s hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hsingle,p,q,hp,hq,hpx,hxq,hpu,hpv,hqu,hqv,hH⟩ := hT t ht
    obtain ⟨hlo,hhi⟩ := singleton_fringe_slack hsingle hp hq hpx hxq hpu hpv hqu hqv
    have hnF : d t ∉ F := by
      intro hm
      obtain ⟨a,b,ha,hb,hab,hd,hout⟩ := hF _ hm
      obtain ⟨_,hu,hv,_,_,huv,_,_,_⟩ := hsingle
      change b-a = (U-L)-((U-L)-(t.2.2-t.2.1)) at hd
      obtain ⟨he₁,he₂⟩ := hA ha hb (hsub hu) (hsub hv) hab huv (by omega)
      rcases hout with h | h
      · exact h (he₁.symm ▸ hu)
      · exact h (he₂.symm ▸ hv)
    have hnR : d t ∉ R := by
      intro hm
      obtain ⟨e,he⟩ := hR _ hm
      have hd : (U-L)-d t = t.2.2-t.2.1 := by dsimp [d]; omega
      rw [hd] at he
      exact singleton_blocks_rectangle hB hS hsingle he
    have hupper : d t ≤ H-2 := by dsimp [d]; omega
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hlo,hupper⟩,hnF⟩,hnR⟩
  have hcard : T.card ≤ (K \ R).card := by
    rw [← Finset.card_image_of_injOn hi]
    exact Finset.card_le_card hdis
  have heq := Finset.card_sdiff_add_card_eq_card hRsub
  change (K \ R).card + R.card = K.card at heq
  change T.card + R.card ≤ K.card
  omega

#print axioms singleton_blocks_rectangle
#print axioms bounded_fringe_joint_capacity

end SidonReflection
