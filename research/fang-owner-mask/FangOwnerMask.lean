import Lean

/-! Finite regression witnesses from Fang's exact balanced block law.
This checks a deliberately weak endpoint mask, not the full cover-zero
profile or the asymptotic Sidon upper bound. -/
namespace FangOwnerMask

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def pairs (a : List Nat) : List (Nat × Nat) :=
  a.flatMap fun x => (a.filter fun y => decide (x < y)).map fun y => (x,y)

def multiplicity (p : List (Nat × Nat)) (d : Nat) : Nat :=
  (p.filter fun e => decide (e.2 - e.1 = d)).length

def endpoint (N w x : Nat) : Bool :=
  decide (x ≤ w ∨ N - w < x)

def endPairs (N w : Nat) (a : List Nat) : List (Nat × Nat) :=
  (pairs a).filter fun e => endpoint N w e.1 || endpoint N w e.2

def midPairs (N w : Nat) (a : List Nat) : List (Nat × Nat) :=
  (pairs a).filter fun e => !(endpoint N w e.1 || endpoint N w e.2)

def sidon (N : Nat) (a : List Nat) : Bool :=
  (List.range N).all fun d => decide (multiplicity (pairs a) d ≤ 1)

def ownerMask (N w : Nat) (a : List Nat) : Bool :=
  (List.range N).all fun d =>
    let e := multiplicity (endPairs N w a) d
    let m := multiplicity (midPairs N w a) d
    decide (e ≤ 1 ∧ (e = 0 ∨ m = 0))

def blockPairs (offset : Nat) : List (List Nat) :=
  (pairs ((List.range 5).map fun x => offset + x + 1)).map
    fun e => [e.1,e.2]

def law10 : List (List Nat) :=
  (blockPairs 0).flatMap fun a => (blockPairs 5).map fun b => a ++ b

def aggregate (d : Nat) : Nat :=
  (law10.map fun a => multiplicity (pairs a) d).foldl (· + ·) 0

theorem exact_law_size : law10.length = 100 := by decide

theorem averaged_histogram :
    ([1,2,3,4,5,6,7,8,9] : List Nat).map aggregate =
    [96,92,88,84,80,64,48,32,16] := by decide

theorem pointwise_failures :
    (law10.filter fun a => !(sidon 10 a)).length = 66 := by decide

theorem mask_survivors :
    (law10.filter fun a => !(sidon 10 a) && ownerMask 10 1 a).length = 36 := by decide

theorem small_witness :
    [1,3,6,9] ∈ law10 ∧
    ownerMask 10 1 [1,3,6,9] = true ∧
    sidon 10 [1,3,6,9] = false := by decide

def a57 : List Nat := [4,10,19,22,23,26,43,51,53]

def apFree (a : List Nat) : Bool :=
  a.all fun x => a.all fun y => a.all fun z =>
    decide (¬ (x < y ∧ y < z ∧ x + z = 2*y))

theorem block57_witness :
    ((a57.filter fun x => decide (1 ≤ x ∧ x ≤ 19)).length = 3) ∧
    ((a57.filter fun x => decide (20 ≤ x ∧ x ≤ 38)).length = 3) ∧
    ((a57.filter fun x => decide (39 ≤ x ∧ x ≤ 57)).length = 3) ∧
    apFree a57 = true ∧ ownerMask 57 10 a57 = true ∧
    sidon 57 a57 = false ∧ multiplicity (midPairs 57 10 a57) 3 = 2 ∧
    multiplicity (midPairs 57 10 a57) 4 = 2 := by decide

#print axioms exact_law_size
#print axioms averaged_histogram
#print axioms pointwise_failures
#print axioms mask_survivors
#print axioms small_witness
#print axioms block57_witness

end FangOwnerMask
