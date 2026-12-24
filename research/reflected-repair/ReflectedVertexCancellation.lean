import ReflectedBucketProjection

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Private-coordinate cancellation means that even graph marks of L1 size
three collapse to a vertex-only relation of L1 size at most the original
total signed multiplicity. No maximum-degree assumption is needed. -/
theorem markCoord_vertex_l1_of_private_zero {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (w : PrivateMark α ι → ℤ)
    (haux : ∀ P : ι, (∑ x,w x*markCoord pair x (.inr P))=0) :
    (∑ i : α, |∑ x,w x*markCoord pair x (.inl i)|) ≤ ∑ x,|w x| := by
  classical
  have ha (P : ι) : w (.inr (.inl P))=w (.inr (.inr P)) := by
    have h := haux P
    simp [Fintype.sum_sum_type,markCoord,mul_ite,Finset.sum_ite_eq'] at h
    omega
  let b (i : α) := w (.inl i)
  let m (P : ι) := w (.inr (.inr P))
  have he (i : α) : (∑ x,w x*markCoord pair x (.inl i)) =
      b i-(∑ P,if i∈pair P then m P else 0) := by
    simp [Fintype.sum_sum_type,markCoord,mul_ite,Finset.sum_ite_eq',b,m]
    rw [sub_eq_add_neg,←Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro P _
    split_ifs <;> simp
  have hterm (i : α) : |∑ x,w x*markCoord pair x (.inl i)| ≤
      |b i|+∑ P,if i∈pair P then |m P| else 0 := by
    rw [he]
    have hab := abs_add_le (b i) (-(∑ P,if i∈pair P then m P else 0))
    rw [←sub_eq_add_neg,abs_neg] at hab
    have hh : |∑ P,if i∈pair P then m P else 0| ≤
        ∑ P,if i∈pair P then |m P| else 0 := by
      calc
        _ ≤ ∑ P,|if i∈pair P then m P else 0| := Finset.abs_sum_le_sum_abs _ _
        _ = _ := by apply Finset.sum_congr rfl; intro P _; split_ifs <;> simp
    linarith
  have hinc (P : ι) : (∑ i : α,if i∈pair P then |m P| else 0)=2*|m P| := by
    rw [←Finset.sum_filter]
    have he : (univ : Finset α).filter (fun i=>i∈pair P)=pair P := by ext i; simp
    rw [he]
    simp [hp]
  calc
    _ ≤ ∑ i : α,(|b i|+∑ P,if i∈pair P then |m P| else 0) :=
      Finset.sum_le_sum (fun i _=>hterm i)
    _ = (∑ i,|b i|)+2*(∑ P,|m P|) := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s:=univ)]
      congr 1
      calc
        _ = ∑ P,2*|m P| := Finset.sum_congr rfl (fun P _=>hinc P)
        _ = _ := by rw [Finset.mul_sum]
    _ = _ := by
      rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
      have hpm : (∑ P,|w (.inr (.inl P))|)=∑ P,|m P| :=
        Finset.sum_congr rfl (fun P _=>congrArg abs (ha P))
      rw [hpm]
      dsimp [b,m]
      ring

end ReflectedRepair

#print axioms ReflectedRepair.markCoord_vertex_l1_of_private_zero

namespace ReflectedRepair

/-- Signed unit vectors and the zero padding letter. -/
def unitLetter {n : ℕ} (p : Option (Bool × Fin n)) (i : Fin n) : ℤ :=
  match p with
  | none => 0
  | some (b,j) => if i=j then (if b then 1 else -1) else 0

/-- A bounded integral L1 vector is a sum of at most k signed unit
letters, with zero padding. -/
theorem bounded_l1_unit_letters {n : ℕ} (k : ℕ) (a : Fin n → ℤ)
    (ha : (∑ i, |a i|)≤(k:ℤ)) :
    ∃ p : Fin k → Option (Bool × Fin n), ∀ i, (∑ j,unitLetter (p j) i)=a i := by
  classical
  induction k generalizing a with
  | zero =>
    refine ⟨fun j=>Fin.elim0 j,?_⟩
    intro i
    have h := Finset.single_le_sum (f:=fun j=>|a j|) (fun j _=>abs_nonneg (a j)) (Finset.mem_univ i)
    have hz : a i=0 := by
      have h' : |a i|≤0 := h.trans ha
      exact abs_eq_zero.mp (le_antisymm h' (abs_nonneg _))
    simp [hz]
  | succ k ih =>
    by_cases hz : a=0
    · refine ⟨fun _=>none,?_⟩
      intro i
      simp [unitLetter,hz]
    have hne : ∃ i, a i≠0 := by
      by_contra h
      push Not at h
      exact hz (funext h)
    obtain ⟨j,hj⟩ := hne
    let p : Option (Bool × Fin n) := some (decide (0<a j),j)
    let b : Fin n → ℤ := fun i=>a i-unitLetter p i
    have hinc (i : Fin n) : |b i|+(if i=j then 1 else 0)=|a i| := by
      by_cases h : i=j
      · subst i
        rcases lt_or_gt_of_ne hj with hneg|hpos
        · have he : b j=a j+1 := by simp [b,p,unitLetter,not_lt.mpr (le_of_lt hneg)]
          have h1 : (if j=j then (1:ℤ) else 0)=1 := by simp
          rw [he,h1,abs_of_nonpos (show a j+1≤0 by omega),abs_of_neg hneg]
          omega
        · have he : b j=a j-1 := by simp [b,p,unitLetter,hpos]
          have h1 : (if j=j then (1:ℤ) else 0)=1 := by simp
          rw [he,h1,abs_of_nonneg (show 0≤a j-1 by omega),abs_of_pos hpos]
          omega
      · simp [b,p,unitLetter,h]
    have hsum : (∑ i, |b i|)+1=∑ i,|a i| := by
      calc
        _ = ∑ i, (|b i|+(if i=j then 1 else 0)) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = _ := Finset.sum_congr rfl (fun i _=>hinc i)
    have hb : (∑ i,|b i|)≤(k:ℤ) := by omega
    obtain ⟨q,hq⟩ := ih b hb
    refine ⟨Fin.cons p q,?_⟩
    intro i
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,hq]
    dsimp [b]
    ring

end ReflectedRepair

#print axioms ReflectedRepair.bounded_l1_unit_letters

namespace ReflectedRepair

/-- One unsigned letter per coordinate, plus the zero letter. -/
def unitBase {n : ℕ} (a : Option (Fin n)) (i : Fin n) : ℤ :=
  if a=some i then 1 else 0

def unitSigned {n : ℕ} : Option (Bool × Fin n) → Bool × Option (Fin n)
  | none => (true,none)
  | some (b,j) => (b,some j)

def flipLetter {κ : Type*} (a : Bool×κ) : Bool×κ := (!a.1,a.2)

theorem signedMark_flip {κ : Type*} (f : κ→ℤ) (a : Bool×κ) :
    signedMark f (flipLetter a) = - signedMark f a := by
  obtain ⟨b,x⟩ := a
  cases b <;> simp [flipLetter,signedMark]

theorem unitLetter_signed {n : ℕ} (a : Option (Bool × Fin n)) (i : Fin n) :
    unitLetter a i = signedMark (fun x=>unitBase x i) (unitSigned a) := by
  rcases a with _ | ⟨b,j⟩
  · simp [unitLetter,unitSigned,unitBase,signedMark]
  · by_cases h : i=j
    · subst j
      cases b <;> simp [unitLetter,unitSigned,unitBase,signedMark]
    · have h' : j≠i := Ne.symm h
      cases b <;> simp [unitLetter,unitSigned,unitBase,signedMark,h,h']

theorem unitBase_active {n : ℕ} (i : Fin n) :
    (activeLetters (@unitBase n) i).card≤2 := by
  have he : activeLetters (@unitBase n) i =
      (univ : Finset Bool) ×ˢ ({some i} : Finset (Option (Fin n))) := by
    ext a
    obtain ⟨b,x⟩ := a
    simp only [activeLetters,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_product,Finset.mem_singleton]
    cases b <;> by_cases h : x=some i <;> simp [unitBase,signedMark,h]
  rw [he,Finset.card_product,Finset.card_univ,Finset.card_singleton]
  decide

theorem l1_collision_form {n : ℕ} (a : Fin n → ℤ)
    (ha : (∑ i,|a i|)≤4) :
    ∃ p : SignedQuad (Option (Fin n)), collisionForm (@unitBase n) p=a := by
  obtain ⟨q,hq⟩ := bounded_l1_unit_letters 4 a (by exact_mod_cast ha)
  refine ⟨(unitSigned (q 0), unitSigned (q 1),
    flipLetter (unitSigned (q 2)), flipLetter (unitSigned (q 3))),?_⟩
  funext i
  have h := hq i
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,unitLetter_signed] at h
  change signedMark (fun x=>unitBase x i) (unitSigned (q 0)) +
    (signedMark (fun x=>unitBase x i) (unitSigned (q 1)) +
    (signedMark (fun x=>unitBase x i) (unitSigned (q 2)) +
     signedMark (fun x=>unitBase x i) (unitSigned (q 3))))=a i at h
  unfold collisionForm
  simp only [signedMark_flip,sub_neg_eq_add]
  linarith

/-- Cubic weights separate all nonzero integral vectors of L1 at most four. -/
theorem bounded_unit_projection (n : ℕ) :
    ∃ w : Fin n→ℤ,
      (∀ i,1≤w i ∧ w i≤((8*(2*(n+1))^3+1:ℕ):ℤ)) ∧
      ∀ a : Fin n→ℤ, (∑ i,|a i|)≤4 → (project w a=0 ↔ a=0) := by
  obtain ⟨w,hw,hf⟩ := bounded_sparse_collision_projection (@unitBase n) 2 unitBase_active
  refine ⟨w,?_,?_⟩
  · intro i
    simpa [Fintype.card_option,Nat.add_comm] using hw i
  · intro a ha
    obtain ⟨p,rfl⟩ := l1_collision_form a ha
    exact hf p

end ReflectedRepair

#print axioms ReflectedRepair.unitBase_active
#print axioms ReflectedRepair.l1_collision_form
#print axioms ReflectedRepair.bounded_unit_projection
