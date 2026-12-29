import Erdos30
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Fresh-mark conflict repair for genuine Sidon sets

The old target of a conflict z+t=u+v is unique for a fixed summand u:
two targets would contradict Sidon or imply z=u. A deleted mark
therefore destroys at most one target-conflict through its target role
and at most one through its old-summand role. No modular or interval
assumptions are necessary. In a perfect difference set every old mark
must occur in a summand pair, giving a universal insertion cost.
-/
namespace Erdos30.InsertionRepair
open Finset

variable {G : Type*} [AddCancelCommMonoid G] [DecidableEq G]

def blockedTargets (A : Finset G) (z : G) : Finset G :=
  A.filter fun t => ∃ u∈A, ∃ v∈A, z+t=u+v

omit [DecidableEq G] in
theorem shared_summand_target_unique (A : Finset G)
    (hS : IsSidon (A : Set G)) {z u t s v w : G}
    (hz : z∉A) (hu : u∈A) (ht : t∈A) (hs : s∈A)
    (hv : v∈A) (hw : w∈A)
    (h : z+t=u+v) (h' : z+s=u+w) : t=s := by
  have hsum : t+w=s+v := by
    apply add_left_cancel (a:=z)
    calc
      z+(t+w) = (z+t)+w := by ac_rfl
      _ = (u+v)+w := by rw [h]
      _ = (u+w)+v := by ac_rfl
      _ = (z+s)+v := by rw [h']
      _ = z+(s+v) := by ac_rfl
  rcases hS t ht s hs w hw v hv hsum with e|e
  · exact e.1
  · have he : z+t=u+t := by rw [h, e.1]
    have hz' : z=u := add_right_cancel he
    exact False.elim (hz (hz'.symm ▸ hu))

/-- Every blocked target that survives in B must lose an old summand.
The surviving targets inject into the deleted set. -/
theorem surviving_target_card (A B : Finset G) (z : G)
    (hBA : B⊆A) (hz : z∉A)
    (hS : IsSidon (A : Set G))
    (hnew : IsSidon (insert z B : Set G)) :
    (blockedTargets A z ∩ B).card ≤ (A\B).card := by
  classical
  let P := blockedTargets A z ∩ B
  have he : ∀ t : ↥P, ∃ u∈A\B,∃ v∈A,z+(t:G)=u+v := by
    intro t
    obtain ⟨ht,htB⟩ := mem_inter.mp t.property
    obtain ⟨_,u,hu,v,hv,h⟩ := mem_filter.mp ht
    by_cases huB : u∈B
    · by_cases hvB : v∈B
      · have he := hnew z (Set.mem_insert _ _)
          u (Set.mem_insert_of_mem _ huB) (t:G) (Set.mem_insert_of_mem _ htB)
          v (Set.mem_insert_of_mem _ hvB) h
        rcases he with e|e
        · exact False.elim (hz (e.1.symm ▸ hu))
        · exact False.elim (hz (e.1.symm ▸ hv))
      · exact ⟨v,mem_sdiff.mpr ⟨hv,hvB⟩,u,hu,by rw [h,add_comm u v]⟩
    · exact ⟨u,mem_sdiff.mpr ⟨hu,huB⟩,v,hv,h⟩
  choose u hu v hv h using he
  let f : ↥P → ↥(A\B) := fun t=>⟨u t,hu t⟩
  have hf : Function.Injective f := by
    intro t s e
    have heq : u t=u s := congrArg Subtype.val e
    have ht : (t:G)∈A := hBA (mem_inter.mp t.property).2
    have hs : (s:G)∈A := hBA (mem_inter.mp s.property).2
    apply Subtype.ext
    apply shared_summand_target_unique A hS hz (mem_sdiff.mp (hu t)).1 ht hs (hv t) (hv s) (h t)
    rw [heq]
    exact h s
  simpa [P] using Fintype.card_le_of_injective f hf

/-- Two roles per removed mark, counted on the SAME old set. -/
theorem fresh_insertion_cost (A B : Finset G) (z : G)
    (hBA : B⊆A) (hz : z∉A)
    (hS : IsSidon (A : Set G))
    (hnew : IsSidon (insert z B : Set G)) :
    (blockedTargets A z).card ≤ 2*(A\B).card := by
  let T := blockedTargets A z
  have hT : T⊆A := filter_subset _ _
  have hsub : T\B⊆A\B := by
    intro t ht
    obtain ⟨ht,hn⟩ := mem_sdiff.mp ht
    exact mem_sdiff.mpr ⟨hT ht,hn⟩
  have h1 : (T\B).card ≤ (A\B).card := card_le_card hsub
  have h2 : (T∩B).card ≤ (A\B).card := surviving_target_card A B z hBA hz hS hnew
  have h3 : (T\B).card+(T∩B).card=T.card := by
    have h := card_sdiff_add_card_eq_card (s:=T∩B) (t:=T) inter_subset_left
    have he : T\(T∩B)=T\B := by ext x; simp
    rw [he] at h
    exact h
  change T.card≤2*(A\B).card
  omega

/-- Colored witnesses retain which side a summand belongs to. A
fixed target has at most one such witness: its ordered color pair
cannot be swapped. -/
def coloredConflicts (A Y : Finset G) (z : G) : Finset (G × (G×G)) :=
  (A ×ˢ (A ×ˢ (A∩Y))).filter fun p =>
    p.2.1 ∉ Y ∧ z+p.1=p.2.1+p.2.2

theorem colored_card_le_targets (A Y : Finset G) (z : G)
    (hS : IsSidon (A : Set G)) :
    (coloredConflicts A Y z).card≤(blockedTargets A z).card := by
  apply card_le_card_of_injOn (fun p : G × (G×G)=>p.1)
  · intro p hp
    obtain ⟨hp,_,he⟩ := mem_filter.mp hp
    obtain ⟨ht,hp⟩ := mem_product.mp hp
    obtain ⟨hu,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨ht,p.2.1,hu,p.2.2,(mem_inter.mp hy).1,he⟩
  · intro p hp q hq e
    obtain ⟨hp,hnu,he⟩ := mem_filter.mp hp
    obtain ⟨hq,hnv,hf⟩ := mem_filter.mp hq
    obtain ⟨_,hp⟩ := mem_product.mp hp
    obtain ⟨_,hq⟩ := mem_product.mp hq
    obtain ⟨hu,hy⟩ := mem_product.mp hp
    obtain ⟨hv,hw⟩ := mem_product.mp hq
    change p.1=q.1 at e
    have hs : p.2.1+p.2.2=q.2.1+q.2.2 := by rw [←he,←hf,e]
    rcases hS p.2.1 hu q.2.1 hv p.2.2 (mem_inter.mp hy).1
      q.2.2 (mem_inter.mp hw).1 hs with h|h
    · exact Prod.ext e (Prod.ext h.1 h.2)
    · exact False.elim (hnu (h.1.symm ▸ (mem_inter.mp hw).2))

theorem simultaneous_colored_bill (A B Y Z : Finset G)
    (hBA : B⊆A) (hS : IsSidon (A : Set G))
    (hfresh : ∀ z∈Z,z∉A)
    (hnew : ∀ z∈Z,IsSidon (insert z B : Set G)) :
    (∑ z∈Z,(coloredConflicts A Y z).card)≤2*Z.card*(A\B).card := by
  calc
    _ ≤ ∑ _z∈Z, 2*(A\B).card := by
      apply sum_le_sum
      intro z hz
      exact (colored_card_le_targets A Y z hS).trans
        (fresh_insertion_cost A B z hBA (hfresh z hz) hS (hnew z hz))
    _ = _ := by simp; ring

end Erdos30.InsertionRepair

namespace Erdos30.InsertionRepair
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A perfect difference set supplies every old mark as a summand in
one of the blocked target sums of any fresh mark. -/
theorem perfect_difference_targets (A : Finset G) (z : G)
    (hS : IsSidon (A : Set G)) (hz : z∉A)
    (hP : ∀ d : G,d≠0→∃ u∈A,∃ v∈A,u-v=d) :
    A.card≤2*(blockedTargets A z).card := by
  classical
  let T := blockedTargets A z
  have hw : ∀ t : ↥T, ∃ u∈A,∃ v∈A,z+(t:G)=u+v :=
    fun t=>(mem_filter.mp t.property).2
  choose u hu v hv he using hw
  let pair : T → Finset G := fun t=>{u t,v t}
  have hcover : A⊆Finset.univ.biUnion pair := by
    intro x hx
    have hn : z-x≠0 := sub_ne_zero.mpr (fun h=>hz (h.symm ▸ hx))
    obtain ⟨b,hb,c,hc,hd⟩ := hP (z-x) hn
    have hs : z+c=x+b := by
      calc
        z+c=(z-x)+(x+c) := by abel
        _=(b-c)+(x+c) := by rw [←hd]
        _=x+b := by abel
    have hct : c∈T := mem_filter.mpr ⟨hc,x,hx,b,hb,hs⟩
    let t : T := ⟨c,hct⟩
    have hsum : x+b=u t+v t := hs.symm.trans (he t)
    rcases hS x hx (u t) (hu t) b hb (v t) (hv t) hsum with h|h
    · exact mem_biUnion.mpr ⟨t,mem_univ _,by simp [pair,h.1]⟩
    · exact mem_biUnion.mpr ⟨t,mem_univ _,by simp [pair,h.1]⟩
  calc
    A.card≤(Finset.univ.biUnion pair).card := card_le_card hcover
    _≤∑ t : T,(pair t).card := card_biUnion_le
    _≤∑ _t : T,2 := by
      apply sum_le_sum
      intro t _
      exact (card_insert_le _ _).trans (by simp)
    _=2*T.card := by simp [Nat.mul_comm]

/-- In a cyclic perfect difference set a fresh insertion, after
arbitrary deletion, costs at least ceil(k/4) old marks. -/
theorem perfect_difference_insertion_cost (A B : Finset G) (z : G)
    (hBA : B⊆A) (hS : IsSidon (A : Set G)) (hz : z∉A)
    (hP : ∀ d : G,d≠0→∃ u∈A,∃ v∈A,u-v=d)
    (hnew : IsSidon (insert z B : Set G)) :
    A.card≤4*(A\B).card := by
  have h1 := perfect_difference_targets A z hS hz hP
  have h2 := fresh_insertion_cost A B z hBA hz hS hnew
  omega

end Erdos30.InsertionRepair
#print axioms Erdos30.InsertionRepair.shared_summand_target_unique
#print axioms Erdos30.InsertionRepair.surviving_target_card
#print axioms Erdos30.InsertionRepair.fresh_insertion_cost
#print axioms Erdos30.InsertionRepair.colored_card_le_targets
#print axioms Erdos30.InsertionRepair.simultaneous_colored_bill
#print axioms Erdos30.InsertionRepair.perfect_difference_targets
#print axioms Erdos30.InsertionRepair.perfect_difference_insertion_cost

namespace Erdos30.InsertionRepair
open Finset

/-- Ordered old summands, with the second in a prescribed color.
A target has at most two ordered representations, including ties. -/
def orderedConflicts (A Y : Finset ℕ) (z : ℕ) : Finset (ℕ×(ℕ×ℕ)) :=
  (A×ˢ(A×ˢ(A∩Y))).filter fun p=>z+p.1=p.2.1+p.2.2

theorem ordered_card_le_targets (A Y : Finset ℕ) (z : ℕ)
    (hS : IsSidon (A:Set ℕ)) :
    (orderedConflicts A Y z).card≤2*(blockedTargets A z).card := by
  let f := fun p : ℕ×(ℕ×ℕ) => (p.1, decide (p.2.1≤p.2.2))
  have h := card_le_card_of_injOn (s:=orderedConflicts A Y z) (t:=blockedTargets A z ×ˢ (univ : Finset Bool)) f
    (by
      intro p hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨ht,hp⟩ := mem_product.mp hp
      obtain ⟨hu,hy⟩ := mem_product.mp hp
      exact mem_product.mpr ⟨mem_filter.mpr ⟨ht,p.2.1,hu,p.2.2,(mem_inter.mp hy).1,he⟩,mem_univ _⟩)
    (by
      intro p hp q hq he
      have htarget := congrArg Prod.fst he
      change p.1=q.1 at htarget
      have hbit := congrArg Prod.snd he
      change decide (p.2.1≤p.2.2)=decide (q.2.1≤q.2.2) at hbit
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      obtain ⟨hq,hq'⟩ := mem_filter.mp hq
      obtain ⟨_,hp⟩ := mem_product.mp hp
      obtain ⟨_,hq⟩ := mem_product.mp hq
      obtain ⟨hu,hy⟩ := mem_product.mp hp
      obtain ⟨hv,hw⟩ := mem_product.mp hq
      have hsum : p.2.1+p.2.2=q.2.1+q.2.2 := by rw [←hp',←hq',htarget]
      rcases hS p.2.1 hu q.2.1 hv p.2.2 (mem_inter.mp hy).1 q.2.2 (mem_inter.mp hw).1 hsum with h|h
      · exact Prod.ext htarget (Prod.ext h.1 h.2)
      · apply Prod.ext htarget
        apply Prod.ext <;> (by_cases hp : p.2.1≤p.2.2 <;>
          by_cases hq : q.2.1≤q.2.2 <;> simp [hp,hq] at hbit <;> omega))
  simpa [Nat.mul_comm] using h

theorem ordered_insertion_cost (A B Y : Finset ℕ) (z : ℕ)
    (hBA : B⊆A) (hS : IsSidon (A:Set ℕ)) (hz : z∉A)
    (hnew : IsSidon (insert z B : Set ℕ)) :
    (orderedConflicts A Y z).card≤4*(A\B).card := by
  have h1 := ordered_card_le_targets A Y z hS
  have h2 := fresh_insertion_cost A B z hBA hz hS hnew
  omega

end Erdos30.InsertionRepair
#print axioms Erdos30.InsertionRepair.ordered_card_le_targets
#print axioms Erdos30.InsertionRepair.ordered_insertion_cost
