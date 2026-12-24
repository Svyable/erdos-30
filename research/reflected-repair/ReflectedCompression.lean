import ReflectedGraph

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Assign small integer coordinates while avoiding a finite family of
nonzero homogeneous hyperplanes. At each coordinate, each constraint
whose last nonzero coefficient is here excludes at most one value. -/
theorem bounded_linear_avoidance {n : ℕ} (F : Finset (Fin n → ℤ))
    (hF : ∀ a∈F, a≠0) (B : ℕ) (hB : F.card<B) :
    ∃ w : Fin n → ℤ, (∀ i, 1≤w i ∧ w i≤(B:ℤ)) ∧
      ∀ a∈F, (∑ i,a i*w i)≠0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_⟩
    intro a ha
    exact (hF a ha (funext (fun i => Fin.elim0 i))).elim
  | succ n ih =>
    let G : Finset (Fin n → ℤ) :=
      (F.filter (fun a => a 0=0)).image (fun a i => a i.succ)
    have hGc : G.card≤F.card :=
      Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))
    have hGn : ∀ a∈G, a≠0 := by
      intro a ha hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      apply hF b hb'.1
      funext i
      refine Fin.cases hb'.2 (fun j => ?_) i
      exact congrFun hz j
    obtain ⟨w,hw,hwa⟩ := ih G hGn (lt_of_le_of_lt hGc hB)
    have hex : ∃ t : Fin B, ∀ a∈F, a 0≠0 →
        a 0*((t.val:ℤ)+1)+(∑ i : Fin n,a i.succ*w i)≠0 := by
      by_contra h
      push Not at h
      let f (t : Fin B) := Classical.choose (h t)
      have hf (t : Fin B) := Classical.choose_spec (h t)
      have hle : (Finset.univ : Finset (Fin B)).card≤F.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t _
          exact (hf t).1
        · intro t _ s _ he
          have ht := (hf t).2.2
          have hs := (hf s).2.2
          change f t 0*((t.val:ℤ)+1)+(∑ i : Fin n,f t i.succ*w i)=0 at ht
          change f s 0*((s.val:ℤ)+1)+(∑ i : Fin n,f s i.succ*w i)=0 at hs
          rw [←he] at hs
          have hm : f t 0*((t.val:ℤ)+1)=f t 0*((s.val:ℤ)+1) := by linarith
          have ht' : f t 0≠0 := (hf t).2.1
          have hts := mul_left_cancel₀ ht' hm
          apply Fin.ext
          omega
      simp at hle
      omega
    obtain ⟨t,ht⟩ := hex
    refine ⟨Fin.cons ((t.val:ℤ)+1) w,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        have := t.isLt
        omega
      · simpa only [Fin.cons_succ] using hw j
    · intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      by_cases h0 : a 0=0
      · rw [h0,zero_mul,zero_add]
        exact hwa _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩)
      · exact ht a ha h0

/-- Allow both signs on every mark, so preserving pair-sum relations
includes all mixed and reflected collision constraints. -/
def signedMark {κ : Type*} (f : κ → ℤ) (p : Bool × κ) : ℤ :=
  if p.1 then f p.2 else -f p.2

def project {n : ℕ} (w v : Fin n → ℤ) : ℤ := ∑ i, v i*w i

abbrev SignedQuad (κ : Type*) := (Bool×κ) × (Bool×κ) × (Bool×κ) × (Bool×κ)

def collisionForm {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (p : SignedQuad κ) (i : Fin n) : ℤ :=
  signedMark (fun x => v x i) p.1 + signedMark (fun x => v x i) p.2.1 -
    signedMark (fun x => v x i) p.2.2.1 - signedMark (fun x => v x i) p.2.2.2

theorem project_signed {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (w : Fin n → ℤ) (a : Bool×κ) :
    project w (fun i => signedMark (fun x => v x i) a) =
      signedMark (fun x => project w (v x)) a := by
  obtain ⟨b,x⟩ := a
  cases b <;> simp [signedMark,project,neg_mul,Finset.sum_neg_distrib]

theorem project_collision {κ : Type*} {n : ℕ} (v : κ → Fin n → ℤ)
    (w : Fin n → ℤ) (p : SignedQuad κ) :
    project w (collisionForm v p) =
      signedMark (fun x => project w (v x)) p.1 +
      signedMark (fun x => project w (v x)) p.2.1 -
      signedMark (fun x => project w (v x)) p.2.2.1 -
      signedMark (fun x => project w (v x)) p.2.2.2 := by
  simp only [project,collisionForm,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  exact congrArg₂ (· - ·)
    (congrArg₂ (· - ·)
      (congrArg₂ (· + ·) (project_signed v w p.1) (project_signed v w p.2.1))
      (project_signed v w p.2.2.1)) (project_signed v w p.2.2.2)

/-- A bounded projection preserves all four signed mark relations
exactly, including all relations that were absent. -/
theorem bounded_collision_projection {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) :
    ∃ w : Fin n → ℤ,
      (∀ i,1≤w i ∧ w i≤(((2*Fintype.card κ)^4+1:ℕ):ℤ)) ∧
      ∀ p : SignedQuad κ, project w (collisionForm v p)=0 ↔ collisionForm v p=0 := by
  classical
  let F : Finset (Fin n → ℤ) :=
    ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).filter (fun a => a≠0)
  have hF : ∀ a∈F,a≠0 := fun a ha => (Finset.mem_filter.mp ha).2
  have hc : F.card≤(2*Fintype.card κ)^4 := by
    calc
      _ ≤ ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (SignedQuad κ)).card := Finset.card_image_le
      _ = _ := by simp [Fintype.card_prod,pow_succ,mul_assoc]
  obtain ⟨w,hw,havoid⟩ := bounded_linear_avoidance F hF ((2*Fintype.card κ)^4+1) (by omega)
  refine ⟨w,hw,?_⟩
  intro p
  constructor
  · intro hp
    by_contra hz
    exact havoid _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hz⟩) hp
  · intro hz
    rw [hz]
    simp [project]

/-- Polynomial rather than exponential magnitude for bounded digits. -/
theorem project_abs_le {n : ℕ} (w v : Fin n → ℤ) (B : ℤ)
    (hw : ∀ i,1≤w i ∧ w i≤B) (hv : ∀ i,|v i|≤1) :
    |project w v|≤(n:ℤ)*B := by
  unfold project
  calc
    _ ≤ ∑ i, |v i*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n,B := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show 0≤w i by have := (hw i).1; omega)]
      have hh := mul_le_mul_of_nonneg_right (hv i) (show 0≤w i by have := (hw i).1; omega)
      simpa using hh.trans (by simpa using (hw i).2)
    _ = _ := by simp

end ReflectedRepair

#print axioms ReflectedRepair.bounded_linear_avoidance
#print axioms ReflectedRepair.project_signed
#print axioms ReflectedRepair.project_collision
#print axioms ReflectedRepair.bounded_collision_projection
#print axioms ReflectedRepair.project_abs_le


namespace ReflectedRepair

/-- A compressed projection is a signed Freiman isomorphism of the
original balanced radix marks (all signed quadruple relations). -/
theorem compressed_signed_marks {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (hv : ∀ a i, |v a i|≤1) :
    ∃ f : κ → ℤ,
      (∀ a,|f a|≤(n:ℤ)*(((2*Fintype.card κ)^4+1:ℕ):ℤ)) ∧
      ∀ p : SignedQuad κ,
        signedMark f p.1+signedMark f p.2.1 =
          signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
        signedMark (fun a => radix (v a)) p.1+
          signedMark (fun a => radix (v a)) p.2.1 =
          signedMark (fun a => radix (v a)) p.2.2.1+
          signedMark (fun a => radix (v a)) p.2.2.2 := by
  classical
  obtain ⟨w,hw,havoid⟩ := bounded_collision_projection v
  refine ⟨fun a => project w (v a),fun a => project_abs_le w (v a) _ hw (hv a),?_⟩
  intro p
  let w₀ : Fin n → ℤ := fun i => 5^i.val
  have hsmall (q : Bool×κ) (i : Fin n) : |signedMark (fun a=>v a i) q|≤1 := by
    obtain ⟨b,a⟩ := q
    cases b <;> simpa [signedMark] using hv a i
  have hc (i : Fin n) : |collisionForm v p i|<5 := by
    have h1 := abs_le.mp (hsmall p.1 i)
    have h2 := abs_le.mp (hsmall p.2.1 i)
    have h3 := abs_le.mp (hsmall p.2.2.1 i)
    have h4 := abs_le.mp (hsmall p.2.2.2 i)
    unfold collisionForm
    exact abs_lt.mpr ⟨by omega,by omega⟩
  have hrad : project w₀ (collisionForm v p)=0 ↔ collisionForm v p=0 := by
    constructor
    · intro h
      exact funext (radix_zero _ hc h)
    · intro h
      rw [h]
      simp [project]
  have h1 := project_collision v w p
  have h2 := project_collision v w₀ p
  change project w₀ (collisionForm v p) =
    signedMark (fun a=>radix (v a)) p.1+
    signedMark (fun a=>radix (v a)) p.2.1-
    signedMark (fun a=>radix (v a)) p.2.2.1-
    signedMark (fun a=>radix (v a)) p.2.2.2 at h2
  constructor
  · intro h
    have hzero : project w (collisionForm v p)=0 := by omega
    have hzero' := hrad.mpr ((havoid p).mp hzero)
    omega
  · intro h
    have hzero : project w₀ (collisionForm v p)=0 := by omega
    have hzero' := (havoid p).mpr (hrad.mp hzero)
    omega

/-- Signed pair equality is already contained in the four-term
equivalence, by padding with one common summand. -/
theorem signed_eq_iff {κ : Type*} (f g : κ → ℤ)
    (h : ∀ p : SignedQuad κ,
      signedMark f p.1+signedMark f p.2.1 =
        signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
      signedMark g p.1+signedMark g p.2.1 =
        signedMark g p.2.2.1+signedMark g p.2.2.2)
    (a b : Bool×κ) : signedMark f a=signedMark f b ↔ signedMark g a=signedMark g b := by
  have hh := h (a,a,b,a)
  constructor
  · intro he
    have hr := hh.mp (by dsimp only; omega)
    dsimp only at hr
    omega
  · intro he
    have hr := hh.mpr (by dsimp only; omega)
    dsimp only at hr
    omega

/-- Every subset of signed labels has exactly the same Sidon property
under an encoding preserving the four-term relations. -/
theorem signed_sidon_iff {κ : Type*} (f g : κ → ℤ)
    (h : ∀ p : SignedQuad κ,
      signedMark f p.1+signedMark f p.2.1 =
        signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
      signedMark g p.1+signedMark g p.2.1 =
        signedMark g p.2.2.1+signedMark g p.2.2.2)
    (S : Set (Bool×κ)) : Sidon (signedMark f '' S) ↔ Sidon (signedMark g '' S) := by
  constructor
  · intro hs x y z w hx hy hz hw he
    obtain ⟨a,ha,hae⟩ := hx
    obtain ⟨b,hb,hbe⟩ := hy
    obtain ⟨c,hc,hce⟩ := hz
    obtain ⟨d,hd,hde⟩ := hw
    rw [←hae,←hbe,←hce,←hde] at he ⊢
    have hm : PairMatch (signedMark f a) (signedMark f b) (signedMark f c) (signedMark f d) :=
      hs ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩ ((h (a,b,c,d)).mpr he)
    rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨(signed_eq_iff f g h a c).mp h1,(signed_eq_iff f g h b d).mp h2⟩
    · exact Or.inr ⟨(signed_eq_iff f g h a d).mp h1,(signed_eq_iff f g h b c).mp h2⟩
  · intro hs x y z w hx hy hz hw he
    obtain ⟨a,ha,hae⟩ := hx
    obtain ⟨b,hb,hbe⟩ := hy
    obtain ⟨c,hc,hce⟩ := hz
    obtain ⟨d,hd,hde⟩ := hw
    rw [←hae,←hbe,←hce,←hde] at he ⊢
    have hm : PairMatch (signedMark g a) (signedMark g b) (signedMark g c) (signedMark g d) :=
      hs ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩ ((h (a,b,c,d)).mp he)
    rcases hm with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Or.inl ⟨(signed_eq_iff f g h a c).mpr h1,(signed_eq_iff f g h b d).mpr h2⟩
    · exact Or.inr ⟨(signed_eq_iff f g h a d).mpr h1,(signed_eq_iff f g h b c).mpr h2⟩

/-- The signed label set of a reflected repair, independent of the
particular integer encoding. -/
def repairLabels {κ : Type*} (I J : Set κ) : Set (Bool×κ) :=
  (fun a => (true,a)) '' J ∪ (fun a => (false,a)) '' I

theorem repairLabels_image {κ : Type*} (f : κ → ℤ) (I J : Set κ) :
    signedMark f '' repairLabels I J = repaired 0 (f '' I) (f '' J) := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    rcases hp with ⟨a,ha,rfl⟩ | ⟨a,ha,rfl⟩
    · exact Or.inl ⟨a,ha,by simp [signedMark]⟩
    · exact Or.inr ⟨f a,⟨a,ha,rfl⟩,by simp [signedMark]⟩
  · rintro (⟨a,ha,rfl⟩ | ⟨y,⟨a,ha,hy⟩,rfl⟩)
    · exact ⟨(true,a),Or.inl ⟨a,ha,rfl⟩,by simp [signedMark]⟩
    · subst y
      exact ⟨(false,a),Or.inr ⟨a,ha,rfl⟩,by simp [signedMark]⟩

/-- Polynomial-size integer graph realization, with exactly the same
repair constraints for every choice of retained labels. -/
theorem privateGraph_compressed {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (hinj : Function.Injective pair) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a, |f a|≤(Fintype.card (α⊕ι):ℤ)*
        (((2*Fintype.card (PrivateMark α ι))^4+1:ℕ):ℤ)) ∧
      Function.Injective f ∧ Sidon (Set.range f) ∧
      (∀ a, -f a∉Set.range f) ∧
      (∀ a, Sidon (insert (-f a) (Set.range f))) ∧
      ∀ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ↔
        (∀ a b : ι⊕ι, Sum.inr a∈J → Sum.inr b∈J → a=b) ∧
        (∀ P,∃ i∈pair P,Sum.inl i∉J) := by
  classical
  let v (a : PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) :=
    markCoord pair a ((Fintype.equivFin (α⊕ι)).symm i)
  obtain ⟨f,hb,h⟩ := compressed_signed_marks v (fun a i => markCoord_abs_le_one pair a _)
  let g := privateEncode pair
  have hg : Function.Injective g := privateEncode_injective pair hp hinj
  have hfg : ∀ p : SignedQuad (PrivateMark α ι),
      signedMark f p.1+signedMark f p.2.1 =
        signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
      signedMark g p.1+signedMark g p.2.1 =
        signedMark g p.2.2.1+signedMark g p.2.2.2 := h
  have hf : Function.Injective f := by
    intro a b he
    apply hg
    exact (signed_eq_iff f g hfg (true,a) (true,b)).mp (by simpa [signedMark] using he)
  have htransfer (I J : Set (PrivateMark α ι)) :
      Sidon (repaired 0 (f '' I) (f '' J)) ↔ Sidon (repaired 0 (g '' I) (g '' J)) := by
    rw [←repairLabels_image,←repairLabels_image]
    exact signed_sidon_iff f g hfg (repairLabels I J)
  refine ⟨f,hb,hf,?_,?_,?_,?_⟩
  · have hs := htransfer ∅ Set.univ
    have hsets (q : PrivateMark α ι → ℤ) : repaired 0 (q '' ∅) (q '' Set.univ) = Set.range q := by
      simp [repaired,reflect]
    rw [hsets f,hsets g] at hs
    exact hs.mpr (privateEncode_sidon pair hp hinj)
  · intro a ⟨b,he⟩
    have he' : signedMark f (false,a)=signedMark f (true,b) := by simpa [signedMark] using he.symm
    have hh := (signed_eq_iff f g hfg (false,a) (true,b)).mp he'
    exact privateEncode_neg_disjoint pair hp a b (by simpa [signedMark,g] using hh)
  · intro a
    have hs := htransfer {a} Set.univ
    have hsets (q : PrivateMark α ι → ℤ) : repaired 0 (q '' {a}) (q '' Set.univ) = insert (-q a) (Set.range q) := by
      ext x
      simp [repaired,reflect]
    rw [hsets f,hsets g] at hs
    exact hs.mpr (privateEncode_single_safe pair hp hinj a)
  · intro J
    have h' := htransfer (Set.range (Sum.inr : ι⊕ι → PrivateMark α ι)) (↑J : Set (PrivateMark α ι))
    have he (q : PrivateMark α ι → ℤ) :
        q '' Set.range (Sum.inr : ι⊕ι → PrivateMark α ι) =
          Set.range (fun x : ι⊕ι => q (.inr x)) := by
      ext x
      constructor
      · rintro ⟨p,⟨a,rfl⟩,rfl⟩
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨.inr a,⟨a,rfl⟩,rfl⟩
    rw [he f,he g] at h'
    exact h'.trans (privateGraph_repair_iff pair hp hinj J)

end ReflectedRepair

#print axioms ReflectedRepair.compressed_signed_marks
#print axioms ReflectedRepair.signed_eq_iff
#print axioms ReflectedRepair.signed_sidon_iff
#print axioms ReflectedRepair.repairLabels_image
#print axioms ReflectedRepair.privateGraph_compressed


namespace ReflectedRepair

/-- A direct decision reduction from Vertex Cover, in polynomially
bounded integer coordinates. No minimum cover needs to be supplied.
Nonempty edge type excludes only the trivial edgeless graph. -/
theorem privateGraph_compressed_decision {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (hinj : Function.Injective pair) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a, |f a|≤(Fintype.card (α⊕ι):ℤ)*
        (((2*Fintype.card (PrivateMark α ι))^4+1:ℕ):ℤ)) ∧
      Function.Injective f ∧ Sidon (Set.range f) ∧
      (∀ a,-f a∉Set.range f) ∧ (∀ a,Sidon (insert (-f a) (Set.range f))) ∧
      ∀ t : ℕ,
      (∃ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ∧
        ((univ \ J).image f).card≤2*Fintype.card ι-1+t) ↔
      (∃ C : Finset α, (∀ P,∃ i∈pair P,i∈C) ∧ C.card≤t) := by
  classical
  obtain ⟨f,hb,hf,hA,hd,hs,hR⟩ := privateGraph_compressed pair hp hinj
  refine ⟨f,hb,hf,hA,hd,hs,?_⟩
  intro t
  constructor
  · rintro ⟨J,hJ,hdel⟩
    obtain ⟨hcap,hcover⟩ := (hR J).mp hJ
    let C : Finset α := (univ : Finset α).filter (fun i=>Sum.inl i∉J)
    let T : Finset (ι⊕ι) := (univ : Finset (ι⊕ι)).filter (fun p=>Sum.inr p∈J)
    have hc : ∀ P,∃ i∈pair P,i∈C := by
      intro P
      obtain ⟨i,hi,hn⟩ := hcover P
      exact ⟨i,hi,by simp [C,hn]⟩
    have hT : T.card≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hcap a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    change (univ \ J).card=C.card+_ at h1
    change _+T.card=_ at h2
    rw [Finset.card_image_of_injective _ hf] at hdel
    exact ⟨C,hc,by omega⟩
  · rintro ⟨C,hC,hsize⟩
    let p : ι := Classical.choice inferInstance
    let J : Finset (PrivateMark α ι) :=
      ((univ \ C).image Sum.inl) ∪ {Sum.inr (Sum.inl p)}
    have hV (i : α) : Sum.inl i∈J ↔ i∉C := by simp [J]
    have hP (q : ι⊕ι) : Sum.inr q∈J ↔ q=Sum.inl p := by simp [J]
    have hsafe := (hR J).mpr ⟨
      fun a b ha hb => ((hP a).mp ha).trans ((hP b).mp hb).symm,
      fun P => by
        obtain ⟨i,hi,hiC⟩ := hC P
        exact ⟨i,hi,fun h => (hV i).mp h hiC⟩⟩
    refine ⟨J,hsafe,?_⟩
    rw [Finset.card_image_of_injective _ hf]
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    have hv : ((univ : Finset α).filter (fun i=>Sum.inl i∉J))=C := by
      ext i
      simp [hV]
    have ht : ((univ : Finset (ι⊕ι)).filter (fun q=>Sum.inr q∈J))={Sum.inl p} := by
      ext q
      simp [hP]
    rw [hv] at h1
    rw [ht,Finset.card_singleton] at h2
    omega

end ReflectedRepair

#print axioms ReflectedRepair.privateGraph_compressed_decision
