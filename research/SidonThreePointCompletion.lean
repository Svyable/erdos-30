import Lean

/-!
# Three-point locality for Sidon completion

The base pair is a translate of G. S. Bloom’s six-mark example
(DOI 10.1016/0097-3165(77)90013-9). The additional set is the fixed candidate pool
`{0,18,37}`; it is not the set of every legal insertion in an ambient interval.
The paper’s example supplies the equal-distance bases, not the completion test.
-/

namespace SidonCompletion

def IsSidon (A : Nat → Prop) : Prop :=
  ∀ ⦃a b c d : Nat⦄, A a → A b → A c → A d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def insertThree (A B : Nat → Prop) (x y z : Nat) (n : Nat) : Prop :=
  A n ∨ (B n ∧ (n = x ∨ n = y ∨ n = z))

theorem tripleLocal (A B : Nat → Prop) (hB : IsSidon B)
    (hLocal : ∀ x y z, IsSidon (insertThree A B x y z)) :
    IsSidon (fun n => A n ∨ B n) := by
  intro a b c d ha hb hc hd h
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd <;>
    first
    | exact hB ha hb hc hd h
    | exact hLocal a b c
        (by first | exact Or.inl ha | exact Or.inr ⟨ha, Or.inl rfl⟩)
        (by first | exact Or.inl hb | exact Or.inr ⟨hb, Or.inr (Or.inl rfl)⟩)
        (by first | exact Or.inl hc | exact Or.inr ⟨hc, Or.inr (Or.inr rfl)⟩)
        (Or.inl hd) h
    | exact hLocal a b d
        (by first | exact Or.inl ha | exact Or.inr ⟨ha, Or.inl rfl⟩)
        (by first | exact Or.inl hb | exact Or.inr ⟨hb, Or.inr (Or.inl rfl)⟩)
        (Or.inl hc)
        (by first | exact Or.inl hd | exact Or.inr ⟨hd, Or.inr (Or.inr rfl)⟩) h
    | exact hLocal a c d
        (by first | exact Or.inl ha | exact Or.inr ⟨ha, Or.inl rfl⟩)
        (Or.inl hb)
        (by first | exact Or.inl hc | exact Or.inr ⟨hc, Or.inr (Or.inl rfl)⟩)
        (by first | exact Or.inl hd | exact Or.inr ⟨hd, Or.inr (Or.inr rfl)⟩) h
    | exact hLocal b c d
        (Or.inl ha)
        (by first | exact Or.inl hb | exact Or.inr ⟨hb, Or.inl rfl⟩)
        (by first | exact Or.inl hc | exact Or.inr ⟨hc, Or.inr (Or.inl rfl)⟩)
        (by first | exact Or.inl hd | exact Or.inr ⟨hd, Or.inr (Or.inr rfl)⟩) h

theorem tripleLocal_iff (A B : Nat → Prop) :
    IsSidon (fun n => A n ∨ B n) ↔
      (IsSidon B ∧ ∀ x y z, IsSidon (insertThree A B x y z)) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a b c d ha hb hc hd
      exact h (Or.inr ha) (Or.inr hb) (Or.inr hc) (Or.inr hd)
    · intro x y z a b c d ha hb hc hd
      exact h (ha.imp id And.left) (hb.imp id And.left) (hc.imp id And.left) (hd.imp id And.left)
  · rintro ⟨hB, hLocal⟩
    exact tripleLocal A B hB hLocal

def sums : List Nat → List Nat
  | [] => []
  | a :: as => (a :: as).map (a + ·) ++ sums as

def distances : List Nat → List Nat
  | [] => []
  | a :: as => as.map (fun b => max a b - min a b) ++ distances as

def leftBase : List Nat := [51,52,55,61,63,68]
def rightBase : List Nat := [51,52,59,62,64,68]
def pool : List Nat := [0,18,37]

def signature (a : List Nat) : List Nat :=
  (List.range 69).filter (fun d => (distances a).contains d)

theorem boundedDistanceData :
    (distances leftBase).all (· < 69) = true ∧
    (distances rightBase).all (· < 69) = true := by decide

theorem equalDifferenceData : signature leftBase = signature rightBase := by decide

theorem samePairData :
    (sums (0 :: 18 :: leftBase)).Nodup ∧ (sums (0 :: 37 :: leftBase)).Nodup ∧
    (sums (18 :: 37 :: leftBase)).Nodup ∧ (sums (0 :: 18 :: rightBase)).Nodup ∧
    (sums (0 :: 37 :: rightBase)).Nodup ∧ (sums (18 :: 37 :: rightBase)).Nodup := by decide

theorem tripleSeparates :
    ¬ (sums (pool ++ leftBase)).Nodup ∧ (sums (pool ++ rightBase)).Nodup := by decide

def check (xs : List Nat) : Bool :=
  xs.all fun a => xs.all fun b => xs.all fun c => xs.all fun d =>
    decide (a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c))

theorem check_iff (xs : List Nat) : check xs = true ↔ IsSidon (· ∈ xs) := by
  unfold check IsSidon
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h a b c d ha hb hc hd
    exact h a ha b hb c hc d hd
  · intro h a ha b hb c hc d hd
    exact h ha hb hc hd

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem pairWitnesses :
    IsSidon (· ∈ (0 :: 18 :: leftBase)) ∧ IsSidon (· ∈ (0 :: 37 :: leftBase)) ∧
    IsSidon (· ∈ (18 :: 37 :: leftBase)) ∧ IsSidon (· ∈ (0 :: 18 :: rightBase)) ∧
    IsSidon (· ∈ (0 :: 37 :: rightBase)) ∧ IsSidon (· ∈ (18 :: 37 :: rightBase)) := by
  simp only [← check_iff]
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem exactSeparation :
    ¬ IsSidon (· ∈ (pool ++ leftBase)) ∧ IsSidon (· ∈ (pool ++ rightBase)) := by
  simp only [← check_iff]
  decide

#print axioms tripleLocal_iff
#print axioms pairWitnesses
#print axioms exactSeparation
#print axioms boundedDistanceData
#print axioms equalDifferenceData
#print axioms samePairData
#print axioms tripleSeparates

end SidonCompletion

