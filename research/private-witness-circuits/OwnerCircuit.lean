import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Lean.Elab.Tactic.Omega

set_option warningAsError true

namespace Erdos30.OwnerCircuit
open Finset

universe u
variable {I : Type u} [DecidableEq I]

/-- A concrete nontrivial repeated sum, including the three-mark
arithmetic-progression case. The witness marks are not assumed distinct. -/
structure Collision where
  x : ℤ
  y : ℤ
  z : ℤ
  t : ℤ
  balance : x+y=z+t
  nontrivial : ¬ ((x=z ∧ y=t) ∨ (x=t ∧ y=z))

def Collision.marks (w : Collision) : Finset ℤ := {w.x,w.y,w.z,w.t}

theorem marks_card_le_four (w : Collision) : w.marks.card ≤ 4 := by
  unfold Collision.marks
  have h1 := Finset.card_insert_le w.x ({w.y,w.z,w.t} : Finset ℤ)
  have h2 := Finset.card_insert_le w.y ({w.z,w.t} : Finset ℤ)
  have h3 := Finset.card_insert_le w.z ({w.t} : Finset ℤ)
  simp only [Finset.card_singleton] at h3
  omega

def Bad (A : Finset ℤ) : Prop := ∃ w : Collision, w.marks ⊆ A

def Sidon (A : Finset ℤ) : Prop := ¬ Bad A

/-- Exact sum formulation used by the repository's IsSidon predicate. -/
theorem sidon_iff_sums (A : Finset ℤ) :
    Sidon A ↔ ∀ x∈A, ∀ y∈A, ∀ z∈A, ∀ t∈A,
      x+y=z+t → (x=z ∧ y=t) ∨ (x=t ∧ y=z) := by
  classical
  constructor
  · intro h x hx y hy z hz t ht he
    by_contra hn
    apply h
    refine ⟨⟨x,y,z,t,he,hn⟩,?_⟩
    intro m hm
    simp only [Collision.marks,Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> assumption
  · intro h
    rintro ⟨w,hw⟩
    exact w.nontrivial (h w.x (hw (by simp [Collision.marks]))
      w.y (hw (by simp [Collision.marks])) w.z (hw (by simp [Collision.marks]))
      w.t (hw (by simp [Collision.marks])) w.balance)

def ownerMarks (E : Finset ℤ) (P : I → Finset ℤ) (J : Finset I) : Finset ℤ :=
  E ∪ J.biUnion P

omit [DecidableEq I] in
theorem ownerMarks_mono {E : Finset ℤ} {P : I → Finset ℤ} {J K : Finset I}
    (h : J ⊆ K) : ownerMarks E P J ⊆ ownerMarks E P K := by
  intro z hz
  rcases Finset.mem_union.mp hz with he | hj
  · exact Finset.mem_union.mpr (Or.inl he)
  · obtain ⟨i,hi,hz⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,h hi,hz⟩))

theorem bad_mono {A B : Finset ℤ} (hsub : A ⊆ B) (h : Bad A) : Bad B := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.trans hsub⟩

/-- Base-aware witness lifting. A collision needs at most one owner
per witness mark outside the mandatory base; overlapping marks are
not counted more than once. This holds for arbitrary owner blocks. -/
theorem cover_small {E M : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : M ⊆ ownerMarks E P J) :
    ∃ K ⊆ J, K.card ≤ (M \ E).card ∧ M ⊆ ownerMarks E P K := by
  classical
  let W := M \ E
  have hex (z : W) : ∃ i ∈ J, z.val ∈ P i := by
    obtain ⟨hz,hne⟩ := Finset.mem_sdiff.mp z.property
    exact Finset.mem_biUnion.mp ((Finset.mem_union.mp (h hz)).resolve_left hne)
  let f (z : W) : I := Classical.choose (hex z)
  have hf (z : W) : f z ∈ J ∧ z.val ∈ P (f z) := Classical.choose_spec (hex z)
  let K := W.attach.image f
  refine ⟨K,?_,?_,?_⟩
  · intro i hi
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hi
    exact (hf z).1
  · exact Finset.card_image_le.trans (by simp [W])
  · intro z hz
    by_cases he : z ∈ E
    · exact Finset.mem_union.mpr (Or.inl he)
    · let a : W := ⟨z,Finset.mem_sdiff.mpr ⟨hz,he⟩⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_attach _ _,rfl⟩,(hf a).2⟩))

/-- Inclusion-minimal forbidden family. This is a collision circuit in
the owner-label hypergraph, not a circuit of a claimed matroid. -/
structure Circuit (E : Finset ℤ) (P : I → Finset ℤ) (J : Finset I) : Prop where
  bad : Bad (ownerMarks E P J)
  proper : ∀ K : Finset I, K ⊂ J → Sidon (ownerMarks E P K)

omit [DecidableEq I] in
theorem exists_circuit {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Bad (ownerMarks E P J)) : ∃ K ⊆ J, Circuit E P K := by
  classical
  induction J using Finset.strongInductionOn
  rename_i J ih
  by_cases hp : ∀ K : Finset I, K ⊂ J → Sidon (ownerMarks E P K)
  · exact ⟨J,Finset.Subset.rfl,⟨h,hp⟩⟩
  · push Not at hp
    obtain ⟨K,hK,hbad⟩ := hp
    have hb : Bad (ownerMarks E P K) := by
      unfold Sidon at hbad
      by_contra hn
      exact hbad hn
    obtain ⟨L,hL,hc⟩ := ih K hK hb
    exact ⟨L,hL.trans hK.1,hc⟩

theorem circuit_witness_budget {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Circuit E P J) (w : Collision)
    (hw : w.marks ⊆ ownerMarks E P J) :
    J.card ≤ (w.marks \ E).card := by
  obtain ⟨K,hK,hcard,hcover⟩ := cover_small hw
  by_cases he : K=J
  · simpa [he] using hcard
  · exact False.elim ((h.proper K (Finset.ssubset_iff_subset_ne.mpr ⟨hK,he⟩)) ⟨w,hcover⟩)

theorem circuit_rank_le_four {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Circuit E P J) : J.card ≤ 4 := by
  obtain ⟨w,hw⟩ := h.bad
  exact (circuit_witness_budget h w hw).trans
    ((Finset.card_le_card Finset.sdiff_subset).trans (marks_card_le_four w))

/-- Every owner of a minimal obstruction owns a PRIVATE mark of
EVERY collision witness. Deleting that owner destroys the witness. -/
theorem private_mark {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Circuit E P J) (w : Collision) (hw : w.marks ⊆ ownerMarks E P J)
    {i : I} (hi : i ∈ J) :
    ∃ z ∈ w.marks, z ∉ E ∧ z ∈ P i ∧
      ∀ j ∈ J, j ≠ i → z ∉ P j := by
  classical
  by_contra hn
  apply h.proper (J.erase i) (Finset.erase_ssubset hi)
  refine ⟨w,?_⟩
  intro z hz
  by_contra hmissing
  have hne : z ∉ E := fun he => hmissing (Finset.mem_union.mpr (Or.inl he))
  obtain ⟨j,hj,hzp⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp (hw hz)).resolve_left hne)
  have heq : j=i := by
    by_contra hneq
    exact hmissing (Finset.mem_union.mpr (Or.inr
      (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hneq,hj⟩,hzp⟩)))
  subst j
  apply hn
  refine ⟨z,hz,hne,hzp,?_⟩
  intro j hj hji hzp'
  exact hmissing (Finset.mem_union.mpr (Or.inr
    (Finset.mem_biUnion.mpr ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,hzp'⟩)))

/-- Rank four means every witness has four distinct marks outside E.
There is no rank-four obstruction supported by an AP or a base mark. -/
theorem rank_four_outside {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Circuit E P J) (hJ : J.card=4) (w : Collision)
    (hw : w.marks ⊆ ownerMarks E P J) :
    w.marks.card = 4 ∧ w.marks \ E = w.marks := by
  have hc := circuit_witness_budget h w hw
  have he := Finset.card_le_card (Finset.sdiff_subset : w.marks \ E ⊆ w.marks)
  have hu := marks_card_le_four w
  exact ⟨by omega,Finset.eq_of_subset_of_card_le Finset.sdiff_subset (by omega)⟩

/-- In rank four the private witness map is a bijection: every
collision mark belongs to exactly one of the four owners in J. -/
theorem rank_four_private_cover {E : Finset ℤ} {P : I → Finset ℤ} {J : Finset I}
    (h : Circuit E P J) (hJ : J.card=4) (w : Collision)
    (hw : w.marks ⊆ ownerMarks E P J) :
    ∀ z ∈ w.marks, z ∉ E ∧ ∃ i ∈ J, z ∈ P i ∧
      ∀ j ∈ J, j ≠ i → z ∉ P j := by
  classical
  let f (i : J) : ℤ := Classical.choose (private_mark h w hw i.property)
  have hf (i : J) : f i ∈ w.marks ∧ f i ∉ E ∧ f i ∈ P i.val ∧
      ∀ j ∈ J, j ≠ i.val → f i ∉ P j := Classical.choose_spec (private_mark h w hw i.property)
  have hfi : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    by_contra hne
    have hj : f i ∈ P j.val := by rw [he]; exact (hf j).2.2.1
    exact (hf i).2.2.2 j.val j.property (Ne.symm hne) hj
  have hsub : J.attach.image f ⊆ w.marks := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact (hf i).1
  have hcard : (J.attach.image f).card = 4 := by
    rw [Finset.card_image_of_injective _ hfi]
    simpa using hJ
  have he := Finset.eq_of_subset_of_card_le hsub
    (by have := marks_card_le_four w; omega)
  intro z hz
  rw [← he] at hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨(hf i).2.1,i.val,i.property,(hf i).2.2.1,(hf i).2.2.2⟩

/-- Exact finite local test; no higher-rank collision constraints exist. -/
theorem sidon_iff_rank_four (E : Finset ℤ) (P : I → Finset ℤ) (J : Finset I) :
    Sidon (ownerMarks E P J) ↔
      ∀ K ⊆ J, K.card ≤ 4 → Sidon (ownerMarks E P K) := by
  constructor
  · intro h K hK _ hb
    exact h (bad_mono (ownerMarks_mono hK) hb)
  · intro h hb
    obtain ⟨K,hK,hc⟩ := exists_circuit hb
    exact h K hK (circuit_rank_le_four hc) hc.bad

/-- Exact hypergraph on a fixed candidate owner map. No optimization
over alternative owner locations is implicit in this definition. -/
noncomputable def circuits (E : Finset ℤ) (P : I → Finset ℤ) (J : Finset I) :
    Finset (Finset I) := by
  classical
  exact J.powerset.filter (Circuit E P)

theorem repair_iff_hits (E : Finset ℤ) (P : I → Finset ℤ) (J D : Finset I) :
    Sidon (ownerMarks E P (J \ D)) ↔
      ∀ K ∈ circuits E P J, ¬ Disjoint K D := by
  classical
  constructor
  · intro h K hK hd
    obtain ⟨hK,hc⟩ := Finset.mem_filter.mp hK
    have hsub : K ⊆ J \ D := by
      intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hK hi,
        fun hD => Finset.disjoint_left.mp hd hi hD⟩
    exact h (bad_mono (ownerMarks_mono hsub) hc.bad)
  · intro h hb
    obtain ⟨K,hK,hc⟩ := exists_circuit hb
    have hm : K ∈ circuits E P J :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hK.trans Finset.sdiff_subset),hc⟩
    apply h K hm
    apply Finset.disjoint_left.mpr
    intro i hi hD
    exact (Finset.mem_sdiff.mp (hK hi)).2 hD

/-- Disjoint collision circuits yield a certified deletion-cost bound.
Each circuit's price is at most every possible deleted owner weight. -/
theorem disjoint_circuit_price {E : Finset ℤ} {P : I → Finset ℤ}
    {J D : Finset I} (hrepair : Sidon (ownerMarks E P (J \ D)))
    (F : Finset (Finset I)) (hF : F ⊆ circuits E P J)
    (hdis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B)
    (w : I → ℕ) (price : Finset I → ℕ)
    (hprice : ∀ A ∈ F, ∀ i ∈ A, price A ≤ w i) :
    (∑ A ∈ F, price A) ≤ ∑ i ∈ J ∩ D, w i := by
  classical
  have hex (A : F) : ∃ i, i ∈ A.val ∧ i ∈ D := by
    have h := (repair_iff_hits E P J D).mp hrepair A.val (hF A.property)
    by_contra hn
    apply h
    apply Finset.disjoint_left.mpr
    intro i hi hD
    exact hn ⟨i,hi,hD⟩
  let f (A : F) := Classical.choose (hex A)
  have hf (A : F) : f A ∈ A.val ∧ f A ∈ D := Classical.choose_spec (hex A)
  have hfi : Function.Injective f := by
    intro A B he
    apply Subtype.ext
    by_contra hne
    have hb : f A ∈ B.val := by rw [he]; exact (hf B).1
    exact Finset.disjoint_left.mp (hdis A.val A.property B.val B.property hne)
      (hf A).1 hb
  have hsub : F.attach.image f ⊆ J ∩ D := by
    intro i hi
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hi
    have hAJ := Finset.mem_powerset.mp (Finset.mem_filter.mp (hF A.property)).1
    exact Finset.mem_inter.mpr ⟨hAJ (hf A).1,(hf A).2⟩
  calc
    (∑ A ∈ F, price A) = ∑ A ∈ F.attach, price A.val := (Finset.sum_attach F price).symm
    _ ≤ ∑ A ∈ F.attach, w (f A) := Finset.sum_le_sum
      (fun A _ => hprice A.val A.property (f A) (hf A).1)
    _ = ∑ i ∈ F.attach.image f, w i := by
      rw [Finset.sum_image (fun _ _ _ _ he => hfi he)]
    _ ≤ ∑ i ∈ J ∩ D, w i := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => Nat.zero_le _)

/-- Computable finite form of the sum test. -/
def FiniteSidon (A : Finset ℤ) : Prop :=
  ∀ x y z t : A, x.val+y.val=z.val+t.val →
    (x.val=z.val ∧ y.val=t.val) ∨ (x.val=t.val ∧ y.val=z.val)

theorem finite_sidon_iff (A : Finset ℤ) : FiniteSidon A ↔ Sidon A := by
  rw [sidon_iff_sums]
  constructor
  · intro h x hx y hy z hz t ht he
    exact h ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨t,ht⟩ he
  · intro h x y z t he
    exact h x.val x.property y.val y.property z.val z.property t.val t.property he

def fixture (i : Fin 4) : Finset ℤ :=
  match i.val with
  | 0 => {0,100}
  | 1 => {1,1000}
  | 2 => {10,10000}
  | _ => {11,100000}

theorem rank_four_bad :
    Bad (ownerMarks ∅ fixture (Finset.univ : Finset (Fin 4))) := by
  refine ⟨⟨0,11,1,10,by decide,by decide⟩,?_⟩
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem rank_four_erases :
    ∀ i : Fin 4, Sidon (ownerMarks ∅ fixture (Finset.univ.erase i)) := by
  have h : ∀ i : Fin 4, FiniteSidon (ownerMarks ∅ fixture (Finset.univ.erase i)) := by
    unfold FiniteSidon
    decide
  intro i
  exact (finite_sidon_iff _).mp (h i)

theorem rank_four_circuit : Circuit ∅ fixture (Finset.univ : Finset (Fin 4)) := by
  refine ⟨rank_four_bad,?_⟩
  intro K hK hb
  have hn : ¬ (Finset.univ : Finset (Fin 4)) ⊆ K := by
    intro h
    exact (Finset.ssubset_iff_subset_ne.mp hK).2 (Finset.Subset.antisymm hK.1 h)
  obtain ⟨i,_,hi⟩ := Finset.not_subset.mp hn
  have hsub : K ⊆ Finset.univ.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun he => hi (he ▸ hj),Finset.mem_univ _⟩
  exact rank_four_erases i (bad_mono (ownerMarks_mono hsub) hb)

#print axioms marks_card_le_four
#print axioms sidon_iff_sums
#print axioms cover_small
#print axioms exists_circuit
#print axioms circuit_witness_budget
#print axioms circuit_rank_le_four
#print axioms private_mark
#print axioms rank_four_outside
#print axioms rank_four_private_cover
#print axioms sidon_iff_rank_four
#print axioms repair_iff_hits
#print axioms disjoint_circuit_price
#print axioms finite_sidon_iff
#print axioms rank_four_bad
#print axioms rank_four_erases
#print axioms rank_four_circuit

end Erdos30.OwnerCircuit

