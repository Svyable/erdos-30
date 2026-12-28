import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace SidonCutOrder
open Finset
variable {k : ℕ}

/-- The cyclic successor on the ordered marks of a circle. -/
def nxt (i : Fin k) : Fin k :=
  ⟨if i.val + 1 < k then i.val + 1 else 0, by
    split <;> omega⟩

/-- Rank of a mark after cutting immediately before mark c. -/
def rank (c i : Fin k) : ℕ :=
  if c.val ≤ i.val then i.val-c.val else i.val+k-c.val

theorem adjacent_iff (c i : Fin k) : rank c i < rank c (nxt i) ↔ c ≠ nxt i := by
  have ic := i.isLt
  have cc := c.isLt
  have val : (nxt i).val = if i.val + 1 < k then i.val+1 else 0 := by
    unfold nxt
    split <;> rfl
  have ee : c ≠ nxt i ↔ c.val ≠ (nxt i).val := not_congr Fin.ext_iff
  rw [ee]
  unfold rank
  rw [val]
  split_ifs <;> omega

theorem nxt_injective : Function.Injective (nxt : Fin k → Fin k) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have e := congrArg Fin.val h
  simp only [nxt] at e
  apply Fin.ext
  split_ifs at e <;> omega

theorem nxt_surjective : Function.Surjective (nxt : Fin k → Fin k) := by
  intro c
  have hc := c.isLt
  let i : Fin k := ⟨if c.val = 0 then k-1 else c.val-1, by
    split <;> omega⟩
  refine ⟨i, Fin.ext ?_⟩
  simp only [nxt, i]
  split_ifs <;> omega

/-- With an arbitrary restriction C on cuts, a set S of clockwise adjacent
orientation demands is feasible iff C has a point outside nxt(S). -/
theorem feasible_iff (C S : Finset (Fin k)) :
    (∃ c ∈ C, ∀ i ∈ S, rank c i < rank c (nxt i)) ↔
      ∃ c ∈ C, c ∉ S.image nxt := by
  constructor
  · rintro ⟨c,hc,h⟩
    refine ⟨c,hc,?_⟩
    rintro hc'
    obtain ⟨i,hi,e⟩ := mem_image.mp hc'
    exact (adjacent_iff c i).mp (h i hi) e.symm
  · rintro ⟨c,hc,h⟩
    exact ⟨c,hc,fun i hi =>
      (adjacent_iff c i).mpr (fun eq => h (mem_image.mpr ⟨i,hi,eq.symm⟩))⟩

/-- The complete clockwise cycle does not lift, and every proper subfamily
does. For k ≥ 3 this is a minimal unsatisfiable subsystem of distinct
complementary-gap coordinates of any cyclic Sidon set of size k. -/
theorem sharp_cyclic_obstruction (S : Finset (Fin k)) :
    (∃ c : Fin k, ∀ i ∈ S, rank c i < rank c (nxt i)) ↔ S ≠ univ := by
  constructor
  · rintro ⟨c,h⟩ eq
    obtain ⟨i,rfl⟩ := nxt_surjective c
    exact (adjacent_iff (nxt i) i).mp (h i (by simp [eq])) rfl
  · intro h
    have exists_missing : ∃ i : Fin k, i ∉ S := by
      by_contra! a
      exact h (eq_univ_of_forall a)
    obtain ⟨i,hi⟩ := exists_missing
    refine ⟨nxt i, fun j hj => (adjacent_iff (nxt i) j).mpr ?_⟩
    intro eq
    exact hi ((nxt_injective eq) ▸ hj)


/-- Exact feasible cut set, for use as an overlap-preserving cut checker. -/
theorem feasible_set (C S : Finset (Fin k)) :
    (C.filter fun c => ∀ i ∈ S, rank c i < rank c (nxt i)) = C \ S.image nxt := by
  ext c
  simp only [mem_filter, mem_sdiff, adjacent_iff, mem_image]
  constructor
  · rintro ⟨hc,all⟩
    refine ⟨hc,?_⟩
    rintro ⟨i,hi,eq⟩
    exact all i hi eq.symm
  · rintro ⟨hc,h⟩
    exact ⟨hc,fun i hi eq => h ⟨i,hi,eq.symm⟩⟩


/-- Any failed orientation system on C has an infeasible subfamily
of at most |C| demands. Each permitted cut contributes at most one demand. -/
theorem obstruction_core {α : Type*} (C : Finset (Fin k)) (S : Finset α)
    (accept : Fin k → α → Prop)
    (h : ¬ ∃ c ∈ C, ∀ a ∈ S, accept c a) :
    ∃ T : Finset α, T ⊆ S ∧ T.card ≤ C.card ∧
      ¬ ∃ c ∈ C, ∀ a ∈ T, accept c a := by
  classical
  have bad (c : {x // x ∈ C}) : ∃ a ∈ S, ¬ accept c.1 a := by
    by_contra! hgood
    exact h ⟨c.1,c.2,hgood⟩
  let pick (c : {x // x ∈ C}) : α := Classical.choose (bad c)
  let T := C.attach.image pick
  have hp (c : {x // x ∈ C}) : pick c ∈ S ∧ ¬ accept c.1 (pick c) :=
    Classical.choose_spec (bad c)
  refine ⟨T,?_,card_image_le.trans_eq card_attach,?_⟩
  · intro a ha
    obtain ⟨c,_,rfl⟩ := mem_image.mp ha
    exact (hp c).1
  · rintro ⟨c,hc,all⟩
    let m : {x // x ∈ C} := ⟨c,hc⟩
    exact (hp m).2 (all (pick m) (mem_image.mpr ⟨m,mem_attach _ _,rfl⟩))

theorem adjacent_obstruction_lower (C S : Finset (Fin k))
    (h : ¬ ∃ c ∈ C, ∀ i ∈ S, rank c i < rank c (nxt i)) :
    C.card ≤ S.card := by
  classical
  have sub : C ⊆ S.image nxt := by
    intro c hc
    by_contra hm
    exact h ((feasible_iff C S).mpr ⟨c,hc,hm⟩)
  exact (card_le_card sub).trans card_image_le


theorem restricted_obstruction_sharp (C : Finset (Fin k)) :
    ∃ S : Finset (Fin k), S.card = C.card ∧
      ¬ ∃ c ∈ C, ∀ i ∈ S, rank c i < rank c (nxt i) := by
  classical
  let e : Fin k ≃ Fin k := Equiv.ofBijective nxt ⟨nxt_injective,nxt_surjective⟩
  let S := C.map e.symm.toEmbedding
  refine ⟨S,card_map _,?_⟩
  rintro ⟨c,hc,all⟩
  have mem : e.symm c ∈ S := mem_map.mpr ⟨c,hc,rfl⟩
  have eqa : nxt (e.symm c) = c := e.apply_symm_apply c
  exact (adjacent_iff c (e.symm c)).mp (all _ mem) eqa.symm


def lift (v : ℤ) (a : Fin k → ℤ) (c i : Fin k) : ℤ :=
  if c.val ≤ i.val then a i - a c else v + a i - a c

def clockwiseGap (v : ℤ) (a : Fin k → ℤ) (i : Fin k) : ℤ :=
  if i.val + 1 < k then a (nxt i) - a i else v + a (nxt i) - a i

/-- The rank condition agrees with actual clockwise gap preservation;
no assumption on the spacings of the marked points is used here. -/
theorem actual_adjacent_gap_iff {v : ℤ} (hv : 0 < v) (a : Fin k → ℤ) (c i : Fin k) :
    lift v a c (nxt i) - lift v a c i = clockwiseGap v a i ↔ c ≠ nxt i := by
  have ic := i.isLt
  have cc := c.isLt
  have val : (nxt i).val = if i.val + 1 < k then i.val+1 else 0 := by
    unfold nxt
    split <;> rfl
  have ee : c ≠ nxt i ↔ c.val ≠ (nxt i).val := not_congr Fin.ext_iff
  rw [ee]
  unfold lift clockwiseGap
  rw [val]
  split_ifs <;> omega

theorem sharp_actual_gap_obstruction {v : ℤ} (hv : 0 < v)
    (a : Fin k → ℤ) (S : Finset (Fin k)) :
    (∃ c : Fin k, ∀ i ∈ S, lift v a c (nxt i) - lift v a c i =
      clockwiseGap v a i) ↔ S ≠ univ := by
  simp only [actual_adjacent_gap_iff hv, ← adjacent_iff]
  exact sharp_cyclic_obstruction S

end SidonCutOrder
#print axioms SidonCutOrder.adjacent_iff
#print axioms SidonCutOrder.feasible_iff
#print axioms SidonCutOrder.sharp_cyclic_obstruction
#print axioms SidonCutOrder.feasible_set
#print axioms SidonCutOrder.obstruction_core
#print axioms SidonCutOrder.adjacent_obstruction_lower
#print axioms SidonCutOrder.restricted_obstruction_sharp
#print axioms SidonCutOrder.actual_adjacent_gap_iff
#print axioms SidonCutOrder.sharp_actual_gap_obstruction
