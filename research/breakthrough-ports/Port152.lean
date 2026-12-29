import Erdos30
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Port 01: location-preserving sum/difference correlation

Donor: the DeepMind formal proof of Erdős 152 (quadratic variant),
mo271/formal-conjectures@ff58c933d53bb807bf85d98a47402703f9f14ed3,
FormalConjectures/ErdosProblems/152.lean, quad_upper / quad_lower.

Independent derivation of the underlying four-point switching.
Unlike the global bound, this keeps BOTH the sum-window and the
difference-window on the same actual quadruple. No code copied.
The actual Erdos30 IsSidon predicate is used (repetitions allowed).
This is a finite coupling, NOT the uniform Joint 2 deficit.
-/

namespace Erdos30.Port152
open Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

abbrev Quad (G : Type*) := (G × G) × (G × G)

def sumKey (p : Quad G) : G := p.1.1 + p.1.2
def diffKey (p : Quad G) : G := p.1.1 - p.2.1

/-- Simultaneously retain the two locations in the same quadruple. -/
def joint (A S D : Finset G) (h : G) : Finset (Quad G) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    sumKey p + h = p.2.1 + p.2.2 ∧ sumKey p ∈ S ∧
      diffKey p ∈ D ∧ diffKey p ≠ 0 ∧ diffKey p+h ≠ 0

/-- The same filter after switching (a,b,c,d) to (a,c,d,b).
The sum label is still a+b, rather than a new independent label. -/
def switched (A S D : Finset G) (h : G) : Finset (Quad G) :=
  ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun p =>
    p.1.1-p.1.2+h = p.2.1-p.2.2 ∧
      p.1.1+p.2.2 ∈ S ∧ p.1.1-p.1.2 ∈ D ∧
      p.1.1-p.1.2 ≠ 0 ∧ p.1.1-p.1.2+h ≠ 0

def switch (p : Quad G) : Quad G := ((p.1.1,p.2.1),(p.2.2,p.1.2))
def unswitch (p : Quad G) : Quad G := ((p.1.1,p.2.2),(p.1.2,p.2.1))

omit [AddCommGroup G] [DecidableEq G] in
theorem switch_left (p : Quad G) : unswitch (switch p)=p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

omit [AddCommGroup G] [DecidableEq G] in
theorem switch_right (p : Quad G) : switch (unswitch p)=p := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rfl

theorem mem_switch (A S D : Finset G) (h : G) (p : Quad G) :
    switch p ∈ switched A S D h ↔ p ∈ joint A S D h := by
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩
  constructor
  · intro hp
    have hp' : ((a,c),(d,b)) ∈ switched A S D h := hp
    simp only [switched, mem_filter, mem_product] at hp'
    obtain ⟨⟨⟨ha,hc⟩,⟨hd,hb⟩⟩,he,hs,hu,hn,hn'⟩ := hp'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,
      Finset.mem_product.mpr ⟨hc,hd⟩⟩, ?_⟩
    change a+b+h=c+d ∧ a+b∈S ∧ a-c∈D ∧ a-c≠0 ∧ a-c+h≠0
    refine ⟨?_,hs,hu,hn,hn'⟩
    apply_fun (fun x : G => x+c+b) at he
    convert he using 1 <;> abel
  · intro hp
    have hp' : ((a,b),(c,d)) ∈ joint A S D h := hp
    obtain ⟨hprod, hcond⟩ := Finset.mem_filter.mp hp'
    obtain ⟨hab,hcd⟩ := Finset.mem_product.mp hprod
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc,hd⟩ := Finset.mem_product.mp hcd
    change a+b+h=c+d ∧ a+b∈S ∧ a-c∈D ∧ a-c≠0 ∧ a-c+h≠0 at hcond
    obtain ⟨he,hs,hu,hn,hn'⟩ := hcond
    change ((a,c),(d,b)) ∈ switched A S D h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨ha,hc⟩,
      Finset.mem_product.mpr ⟨hd,hb⟩⟩, ?_⟩
    change a-c+h=d-b ∧ a+b∈S ∧ a-c∈D ∧ a-c≠0 ∧ a-c+h≠0
    refine ⟨?_,hs,hu,hn,hn'⟩
    apply_fun (fun x : G => x-c-b) at he
    convert he using 1 <;> abel

/-- Exact local transport, with no Sidon hypothesis. -/
theorem joint_switch_card (A S D : Finset G) (h : G) :
    (joint A S D h).card = (switched A S D h).card := by
  apply le_antisymm
  · apply Finset.card_le_card_of_injOn switch
    · intro p hp
      exact (mem_switch A S D h p).2 hp
    · intro p _ q _ he
      have := congrArg unswitch he
      simpa only [switch_left] using this
  · apply Finset.card_le_card_of_injOn unswitch
    · intro p hp
      apply (mem_switch A S D h (unswitch p)).1
      rwa [switch_right]
    · intro p _ q _ he
      have := congrArg switch he
      simpa only [switch_right] using this

omit [DecidableEq G] in
/-- Nonzero difference uniqueness in the repository's actual API. -/
theorem nonzero_diff_unique {A : Finset G} (hA : IsSidon (A : Set G))
    {a b c d : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (hn : a-b ≠ 0) (he : a-b=c-d) : a=c ∧ b=d := by
  have hs : a+d=c+b := by
    apply_fun (fun x : G => x+b+d) at he
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using he
  rcases hA a ha c hc d hd b hb hs with hh | hh
  · exact ⟨hh.1,hh.2.symm⟩
  · exact False.elim (hn (sub_eq_zero.mpr hh.1))

/-- One real nonzero lag spends at most one quadruple, with the
sum location still retained. Both exceptional diagonals are excluded. -/
theorem switched_lag_injective (A S D : Finset G) (h : G)
    (hA : IsSidon (A : Set G)) :
    Set.InjOn (fun p : Quad G => p.1.1-p.1.2)
      (switched A S D h : Set (Quad G)) := by
  rintro ⟨⟨a,c⟩,⟨d,b⟩⟩ hp ⟨⟨a',c'⟩,⟨d',b'⟩⟩ hq he
  have hp' : ((a,c),(d,b)) ∈ switched A S D h := hp
  have hq' : ((a',c'),(d',b')) ∈ switched A S D h := hq
  simp only [switched, mem_filter, mem_product] at hp' hq'
  obtain ⟨⟨⟨ha,hc⟩,⟨hd,hb⟩⟩,hs,_,_,hn,hn'⟩ := hp'
  obtain ⟨⟨⟨ha',hc'⟩,⟨hd',hb'⟩⟩,hs',_,_,_,_⟩ := hq'
  change a-c=a'-c' at he
  obtain ⟨ea,ec⟩ := nonzero_diff_unique hA ha hc ha' hc' hn he
  have hnb : d-b ≠ 0 := hs ▸ hn'
  have hed : d-b=d'-b' := by rw [← hs, ← hs', he]
  obtain ⟨ed,eb⟩ := nonzero_diff_unique hA hd hb hd' hb' hnb hed
  subst a'; subst c'; subst d'; subst b'
  rfl

/-- A strict common-lag budget, not two independently maximized counts. -/
theorem joint_card_le_lag_window (A S D : Finset G) (h : G)
    (hA : IsSidon (A : Set G)) :
    (joint A S D h).card ≤ D.card := by
  rw [joint_switch_card]
  apply Finset.card_le_card_of_injOn (fun p : Quad G => p.1.1-p.1.2)
  · intro p hp
    have hh := (Finset.mem_filter.mp hp).2
    exact hh.2.2.1
  · exact switched_lag_injective A S D h hA

/-- The exact pointwise 4-bit stencil in the #152 donor. Written for
integer indicators; summing needs actual compatible translates. -/
theorem four_bit_stencil (a b c d : ℤ)
    (ha : a=0 ∨ a=1) (hb : b=0 ∨ b=1)
    (hc : c=0 ∨ c=1) (hd : d=0 ∨ d=1) :
    a+b+c+a*c+b*d ≥ a*b+2*b*c+c*d+a*d := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num

#print axioms Erdos30.Port152.switch_left
#print axioms Erdos30.Port152.switch_right
#print axioms Erdos30.Port152.mem_switch
#print axioms Erdos30.Port152.joint_switch_card
#print axioms Erdos30.Port152.nonzero_diff_unique
#print axioms Erdos30.Port152.switched_lag_injective
#print axioms Erdos30.Port152.joint_card_le_lag_window
#print axioms Erdos30.Port152.four_bit_stencil
end Erdos30.Port152
