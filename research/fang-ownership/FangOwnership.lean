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
  cases r with
  | zero => decide
  | succ r =>
    rw [show 1 - (r+1) = 0 by omega, show (r+1)-1 = r by omega]
    change (1 : Int) - (Int.ofNat r + 1) = 0 - Int.ofNat r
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

/-- The averaged block-law support member is not Sidon even though its
signed triangular deficit vanishes and it has no nontrivial AP. -/
def DifferenceUnique (A : List Nat) : Prop :=
  ∀ d : Nat, 0 < d → owners A d ≤ 1

theorem not_difference_unique : ¬ DifferenceUnique marks := by
  intro h
  have h3 := h 3 (by decide)
  rw [repeated_gap] at h3
  omega

theorem signed_zero_does_not_imply_unique :
    signed marks 19 = 0 ∧ apFree marks = true ∧ ¬ DifferenceUnique marks :=
  ⟨exact_defects.2.2.1, progression_free, not_difference_unique⟩

/-- Within-zone ownership at a specified difference. -/
def zoneOwners (A : List Nat) (lo hi d : Nat) : Nat :=
  owners (A.filter (fun a => decide (lo ≤ a ∧ a ≤ hi))) d

theorem cross_zone_gap_three :
    zoneOwners marks 1 19 3 = 1 ∧
    zoneOwners marks 20 38 3 = 1 ∧
    zoneOwners marks 39 57 3 = 1 := by decide

/-- The exact rational fourth-power threshold, with denominators cleared:
(3^(3/4)/4)^4 * (2*sqrt(2)/3)^4 = 1/12.
This checks the arithmetic only, not Fang's analytic inequality. -/
theorem threshold_arithmetic : 12 * 27 * 64 = (256 : Nat) * 81 := by decide

#print axioms signed_multiplicity_identity
#print axioms progression_free
#print axioms repeated_gap
#print axioms ownership_witness
#print axioms exact_defects
#print axioms not_difference_unique
#print axioms signed_zero_does_not_imply_unique
#print axioms cross_zone_gap_three
#print axioms threshold_arithmetic
end FangOwnership
