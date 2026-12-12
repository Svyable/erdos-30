import Mathlib
import Erdos30

/-! Endpoint–middle reflection. The existing `IsSidon` predicate is used
directly on integers. The reflection of a middle mark through the sum of
two endpoint marks is forbidden. Distinct colliding triples have an
injective signed-difference signature. No asymptotic coefficient is claimed. -/
namespace SidonEndpointReflection

structure Triple where
  l : ℤ
  m : ℤ
  r : ℤ
  deriving DecidableEq

def Valid (A : Set ℤ) (t : Triple) : Prop :=
  t.l ∈ A ∧ t.m ∈ A ∧ t.r ∈ A ∧ t.l < t.m ∧ t.m < t.r

def reflect (t : Triple) : ℤ := t.l + t.r - t.m

def Collision (A : Set ℤ) (p : Triple × Triple) : Prop :=
  Valid A p.1 ∧ Valid A p.2 ∧ p.1 ≠ p.2 ∧ reflect p.1 = reflect p.2

def signature (p : Triple × Triple) : ℤ × ℤ :=
  (p.1.l - p.2.l, p.1.r - p.2.r)

def SignedGap (B : Set ℤ) (d : ℤ) : Prop :=
  ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧ x-y = d

def InBlocks (L M R : Set ℤ) (t : Triple) : Prop :=
  t.l ∈ L ∧ t.m ∈ M ∧ t.r ∈ R

private theorem triple_eq {t u : Triple} (hl : t.l = u.l)
    (hm : t.m = u.m) (hr : t.r = u.r) : t = u := by
  cases t
  cases u
  simp_all

/-- Nonzero signed differences have unique ordered owners. -/
theorem diff_owner {A : Set ℤ} (hA : IsSidon A) {a b c d : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hne : a ≠ b) (h : a-b = c-d) : a = c ∧ b = d := by
  rcases hA a ha c hc d hd b hb (by omega) with h' | h'
  · exact ⟨h'.1, h'.2.symm⟩
  · exact False.elim (hne h'.1)

/-- Every reflected middle mark is outside the entire Sidon set. -/
theorem reflection_forbidden {A : Set ℤ} (hA : IsSidon A) {t : Triple}
    (ht : Valid A t) : reflect t ∉ A := by
  intro hx
  rcases ht with ⟨hl,hm,hr,hlm,hmr⟩
  have hsum : t.l + t.r = t.m + reflect t := by
    unfold reflect
    omega
  rcases hA t.l hl t.m hm t.r hr (reflect t) hx hsum with h | h
  · omega
  · omega

private theorem same_left {A : Set ℤ} (hA : IsSidon A) {t u : Triple}
    (ht : Valid A t) (hu : Valid A u) (he : reflect t = reflect u)
    (hl : t.l = u.l) : t = u := by
  rcases ht with ⟨_,hm,hr,_,hmr⟩
  rcases hu with ⟨_,hm',hr',_,_⟩
  unfold reflect at he
  have h := diff_owner hA hr hm hr' hm' (by omega) (by omega)
  exact triple_eq hl h.2 h.1

private theorem same_right {A : Set ℤ} (hA : IsSidon A) {t u : Triple}
    (ht : Valid A t) (hu : Valid A u) (he : reflect t = reflect u)
    (hr : t.r = u.r) : t = u := by
  rcases ht with ⟨hl,hm,_,hlm,_⟩
  rcases hu with ⟨hl',hm',_,_,_⟩
  unfold reflect at he
  have h := diff_owner hA hl hm hl' hm' (by omega) (by omega)
  exact triple_eq h.1 h.2 hr

private theorem same_middle {A : Set ℤ} (hA : IsSidon A) {t u : Triple}
    (ht : Valid A t) (hu : Valid A u) (he : reflect t = reflect u)
    (hm : t.m = u.m) : t = u := by
  rcases ht with ⟨hl,_,hr,hlm,hmr⟩
  rcases hu with ⟨hl',_,hr',hlm',hmr'⟩
  unfold reflect at he
  rcases hA t.l hl u.l hl' t.r hr u.r hr' (by omega) with h | h
  · exact triple_eq h.1 hm h.2
  · omega

/-- Any nontrivial collision changes all three coordinates, so no zero
difference occurs in its signature or in the middle coordinate. -/
theorem collision_changes {A : Set ℤ} (hA : IsSidon A) {p : Triple × Triple}
    (hp : Collision A p) :
    p.1.l ≠ p.2.l ∧ p.1.m ≠ p.2.m ∧ p.1.r ≠ p.2.r := by
  rcases hp with ⟨ht,hu,hne,he⟩
  exact ⟨fun h => hne (same_left hA ht hu he h),
    fun h => hne (same_middle hA ht hu he h),
    fun h => hne (same_right hA ht hu he h)⟩

/-- The exact additive relation on signed coordinate differences. -/
theorem collision_gap_relation {A : Set ℤ} {p : Triple × Triple}
    (hp : Collision A p) :
    (signature p).1 + (signature p).2 = p.1.m-p.2.m := by
  have h := hp.2.2.2
  unfold reflect at h
  change (p.1.l-p.2.l)+(p.1.r-p.2.r) = p.1.m-p.2.m
  omega

/-- The ordered collision is recovered uniquely from the left and right
signed differences, using the sum of these differences for the middle. -/
theorem signature_injective {A : Set ℤ} (hA : IsSidon A)
    {p q : Triple × Triple} (hp : Collision A p) (hq : Collision A q)
    (he : signature p = signature q) : p = q := by
  have hc := collision_changes hA hp
  have hrp := collision_gap_relation hp
  have hrq := collision_gap_relation hq
  have hl : p.1.l-p.2.l = q.1.l-q.2.l := congrArg Prod.fst he
  have hr : p.1.r-p.2.r = q.1.r-q.2.r := congrArg Prod.snd he
  have hm : p.1.m-p.2.m = q.1.m-q.2.m := by
    rw [he] at hrp
    omega
  have el := diff_owner hA hp.1.1 hp.2.1.1 hq.1.1 hq.2.1.1 hc.1 hl
  have em := diff_owner hA hp.1.2.1 hp.2.1.2.1 hq.1.2.1 hq.2.1.2.1 hc.2.1 hm
  have er := diff_owner hA hp.1.2.2.1 hp.2.1.2.2.1 hq.1.2.2.1 hq.2.1.2.2.1 hc.2.2 hr
  exact Prod.ext (triple_eq el.1 em.1 er.1) (triple_eq el.2 em.2 er.2)

/-- The image of the signature is precisely the additive triples of
nonzero signed gaps of the three ordered blocks. -/
theorem signature_exact {A L M R : Set ℤ} (hA : IsSidon A)
    (hL : L ⊆ A) (hM : M ⊆ A) (hR : R ⊆ A)
    (hLM : ∀ l ∈ L, ∀ m ∈ M, l < m)
    (hMR : ∀ m ∈ M, ∀ r ∈ R, m < r) (u v : ℤ) :
    (∃ p : Triple × Triple, InBlocks L M R p.1 ∧ InBlocks L M R p.2 ∧
      Collision A p ∧ signature p = (u,v)) ↔
    SignedGap L u ∧ SignedGap R v ∧ SignedGap M (u+v) := by
  constructor
  · rintro ⟨p,hp,hq,hc,he⟩
    have hn := collision_changes hA hc
    have hh := collision_gap_relation hc
    rw [he] at hh
    have hl : p.1.l-p.2.l = u := congrArg Prod.fst he
    have hr : p.1.r-p.2.r = v := congrArg Prod.snd he
    exact ⟨⟨p.1.l,hp.1,p.2.l,hq.1,hn.1,hl⟩,
      ⟨p.1.r,hp.2.2,p.2.r,hq.2.2,hn.2.2,hr⟩,
      ⟨p.1.m,hp.2.1,p.2.m,hq.2.1,hn.2.1,hh.symm⟩⟩
  · rintro ⟨⟨l,hl,l',hl',hne,hu⟩,⟨r,hr,r',hr',_,hv⟩,
      ⟨m,hm,m',hm',_,hw⟩⟩
    let t : Triple := ⟨l,m,r⟩
    let s : Triple := ⟨l',m',r'⟩
    refine ⟨(t,s),⟨hl,hm,hr⟩,⟨hl',hm',hr'⟩,?_,?_⟩
    · refine ⟨⟨hL hl,hM hm,hR hr,hLM l hl m hm,hMR m hm r hr⟩,
        ⟨hL hl',hM hm',hR hr',hLM l' hl' m' hm',hMR m' hm' r' hr'⟩,?_,?_⟩
      · intro h
        exact hne (congrArg Triple.l h)
      · change l+r-m = l'+r'-m'
        omega
    · change (l-l',r-r') = (u,v)
      rw [hu,hv]

/-- Finite cardinality bound using only the two endpoint signed-gap sets.
No independence or approximation is used. -/
theorem collision_count_le {A : Set ℤ} (hA : IsSidon A)
    (C : Finset (Triple × Triple)) (DL DR : Finset ℤ)
    (hc : ∀ p ∈ C, Collision A p)
    (hl : ∀ p ∈ C, (signature p).1 ∈ DL)
    (hr : ∀ p ∈ C, (signature p).2 ∈ DR) :
    C.card ≤ DL.card * DR.card := by
  classical
  have hinj : Set.InjOn signature (↑C : Set (Triple × Triple)) := by
    intro p hp q hq he
    exact signature_injective hA (hc p hp) (hc q hq) he
  have hsub : C.image signature ⊆ DL.product DR := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨hl p hp,hr p hp⟩
  calc
    C.card = (C.image signature).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (DL.product DR).card := Finset.card_le_card hsub
    _ = DL.card * DR.card := by simp

#print axioms diff_owner
#print axioms reflection_forbidden
#print axioms collision_changes
#print axioms collision_gap_relation
#print axioms signature_injective
#print axioms signature_exact
#print axioms collision_count_le

end SidonEndpointReflection
