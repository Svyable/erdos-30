import Lean

/-! Finite stress test of endpoint ownership against a support member
of Fang's averaged-difference block law (Hexagon 2612.01079v1).
This does not prove the asymptotic paper or a Sidon bound. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

namespace FangOwnership

def marks : List Nat := [8,11,16,23,26,32,42,45,54]

def owners (A : List Nat) (d : Nat) : Nat :=
  (A.flatMap (fun a => A.filter (fun b => decide (a < b ∧ b-a=d)))).length

def apFree (A : List Nat) : Bool :=
  A.all (fun a => A.all (fun b => A.all (fun c =>
    decide (a = b ∨ b = c ∨ a+c ≠ 2*b))))

def missing (A : List Nat) (T : Nat) : Nat :=
  ((List.range T).filter (fun d => decide (0<d ∧ owners A d=0))).foldl
    (fun acc d => acc+(T-d)) 0

def excess (A : List Nat) (T : Nat) : Nat :=
  (List.range T).foldl
    (fun acc d => if d=0 then acc else acc+(T-d)*(owners A d-1)) 0

def signed (A : List Nat) (T : Nat) : Int :=
  (List.range T).foldl
    (fun acc d => if d=0 then acc else acc+(Int.ofNat (T-d))*(1-Int.ofNat (owners A d))) 0

def collisions (A : List Nat) (N : Nat) : Nat :=
  (List.range N).foldl (fun acc d =>
    acc+owners A d*(owners A d-1)/2) 0

theorem signed_multiplicity_identity (r : Nat) :
    (1 : Int) - Int.ofNat r = Int.ofNat (1-r) - Int.ofNat (r-1) := by
  omega

theorem progression_free : apFree marks = true := by decide

theorem repeated_gap : owners marks 3 = 3 := by decide

theorem ownership_witness :
    (8 : Nat) ∈ marks ∧ 11 ∈ marks ∧ 23 ∈ marks ∧ 26 ∈ marks ∧
    42 ∈ marks ∧ 45 ∈ marks ∧
    11-8=3 ∧ 26-23=3 ∧ 45-42=3 := by decide

theorem exact_defects :
    missing marks 19 = 65 ∧ excess marks 19 = 65 ∧
    signed marks 19 = 0 ∧ collisions marks 57 = 12 := by decide

#print axioms signed_multiplicity_identity
#print axioms progression_free
#print axioms repeated_gap
#print axioms ownership_witness
#print axioms exact_defects
end FangOwnership
