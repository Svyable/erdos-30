import ReflectedRadix

open scoped BigOperators
namespace ReflectedRepair

/-- A zero-weight relation with at most four signed occurrences is trivial
when the auxiliary pair labels have distinct two-element incidence sets. -/
theorem weight_zero_small_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (pair : ι → Finset α) (hpair : ∀ P,(pair P).card=2)
    (hinj : Function.Injective pair)
    (base : α → ℤ) (plus minus : ι → ℤ) (haux : ∀ P, plus P=minus P)
    (hbase : ∀ i, base i=∑ P, if i∈pair P then minus P else 0)
    (hzero : (∑ i,base i)+(∑ P,plus P)+(∑ P,minus P)=0)
    (hsmall : (∑ i,|base i|)+(∑ P,|plus P|)+(∑ P,|minus P|)≤4) :
    (∀ i,base i=0) ∧ (∀ P,plus P=0) ∧ (∀ P,minus P=0) := by
  classical
  have hcharge := relation_charge pair hpair base plus minus haux hbase
  have hsum : (∑ P,minus P)=0 := by omega
  have habs : (∑ P,|plus P|)=∑ P,|minus P| :=
    Finset.sum_congr rfl (fun P _ => congrArg abs (haux P))
  have hbnon : 0 ≤ ∑ i,|base i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hmcap : (∑ P,|minus P|)≤2 := by omega
  have hmzero : ∀ P,minus P=0 := by
    intro P
    by_contra hP
    have hPa : 1≤|minus P| := by
      have h := abs_pos.mpr hP
      omega
    have hQex : ∃ Q, Q≠P ∧ minus Q≠0 := by
      by_contra! hnone
      have he : (∑ Q,minus Q)=minus P := by
        rw [Finset.sum_eq_single P]
        · intro Q _ hne
          exact hnone Q hne
        · simp
      omega
    obtain ⟨Q,hQP,hQ⟩ := hQex
    have hQa : 1≤|minus Q| := by
      have h := abs_pos.mpr hQ
      omega
    have htwo : |minus P|+|minus Q|≤∑ R,|minus R| := by
      exact Finset.add_le_sum (fun R _ => abs_nonneg (minus R))
        (Finset.mem_univ P) (Finset.mem_univ Q) hQP.symm
    have htotal : (∑ R,|minus R|)=2 := by omega
    have hbzero : (∑ i,|base i|)=0 := by omega
    have hbaseZero (i : α) : base i=0 := by
      have hle := Finset.single_le_sum (f := fun i => |base i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      change |base i| ≤ ∑ j, |base j| at hle
      rw [hbzero] at hle
      exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
    have hrest (R : ι) (hRP : R≠P) (hRQ : R≠Q) : minus R=0 := by
      have hsub : ({P,Q,R} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun i _ _ => abs_nonneg (minus i))
      change (∑ i ∈ ({P,Q,R} : Finset ι), |minus i|) ≤ ∑ i,|minus i| at hle
      have hs : (∑ i ∈ ({P,Q,R} : Finset ι), |minus i|) =
          |minus P|+|minus Q|+|minus R| := by
        simp [hQP.symm,hRP.symm,hRQ.symm,add_assoc]
      have hle' : |minus P| + |minus Q| + |minus R| ≤ 2 := by
        calc
          _ = ∑ j ∈ ({P,Q,R} : Finset ι), |minus j| := hs.symm
          _ ≤ ∑ j, |minus j| := hle
          _ = 2 := htotal
      have hz : |minus R| ≤ 0 := by linarith
      exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
    have hPQset : pair P≠pair Q := fun he => hQP (hinj he).symm
    have hnot : ¬ pair P ⊆ pair Q := by
      intro hs
      exact hPQset (Finset.eq_of_subset_of_card_le hs (by rw [hpair,hpair]))
    obtain ⟨i,hiP,hiQ⟩ := Finset.not_subset.mp hnot
    have hinc : (∑ R, if i∈pair R then minus R else 0)=minus P := by
      rw [Finset.sum_eq_single P]
      · simp [hiP]
      · intro R _ hne
        by_cases hRQ : R=Q
        · subst R
          simp [hiQ]
        · rw [hrest R hne hRQ]
          split_ifs <;> rfl
      · simp
    rw [←hbase i] at hinc
    exact hP (hinc.symm.trans (hbaseZero i))
  exact ⟨fun i => by simp [hbase,hmzero],fun P => (haux P).trans (hmzero P),hmzero⟩

end ReflectedRepair

#print axioms ReflectedRepair.weight_zero_small_relation

namespace ReflectedRepair

/-- Old labels: a vertex mark, a private positive mark, or its private
negative mate. The coordinates consist of vertices and private pairs. -/
abbrev PrivateMark (α ι : Type*) := α ⊕ (ι ⊕ ι)

def markCoord {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (pair : ι → Finset α) : PrivateMark α ι → α ⊕ ι → ℤ
  | .inl i, .inl j => if i=j then 1 else 0
  | .inl _, .inr _ => 0
  | .inr (.inl _), .inl _ => 0
  | .inr (.inl P), .inr Q => if P=Q then 1 else 0
  | .inr (.inr P), .inl j => if j∈pair P then -1 else 0
  | .inr (.inr P), .inr Q => if P=Q then -1 else 0

theorem markCoord_abs_le_one {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    (pair : ι → Finset α) (x : PrivateMark α ι) (j : α ⊕ ι) :
    |markCoord pair x j|≤1 := by
  rcases x with i | (P | P) <;> rcases j with j | Q <;>
    simp only [markCoord] <;> split_ifs <;> norm_num

/-- The concrete free-lattice coordinate matrix enforces precisely the
private-pair and vertex incidence equations. -/
theorem markCoord_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (w : PrivateMark α ι → ℤ)
    (hv : ∀ j, (∑ x, w x * markCoord pair x j)=0) :
    (∀ P, w (.inr (.inl P))=w (.inr (.inr P))) ∧
    (∀ i, w (.inl i)=∑ P, if i∈pair P then w (.inr (.inr P)) else 0) := by
  classical
  constructor
  · intro P
    have h := hv (.inr P)
    simp [Fintype.sum_sum_type, markCoord, mul_ite, Finset.sum_ite_eq',
      Finset.sum_neg_distrib] at h
    omega
  · intro i
    have h := hv (.inl i)
    simp [Fintype.sum_sum_type, markCoord, mul_ite, Finset.sum_ite_eq'] at h
    have he : (∑ P, if i∈pair P then -w (.inr (.inr P)) else 0) =
        -(∑ P, if i∈pair P then w (.inr (.inr P)) else 0) := by
      rw [←Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro P _
      split_ifs <;> simp
    rw [he] at h
    omega

theorem markCoord_charge {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (w : PrivateMark α ι → ℤ)
    (hv : ∀ j, (∑ x, w x * markCoord pair x j)=0) :
    (∑ x,w x)=4*(∑ P,w (.inr (.inr P))) := by
  obtain ⟨ha,hb⟩ := markCoord_relation pair w hv
  have h := relation_charge pair hp (fun i => w (.inl i))
    (fun P => w (.inr (.inl P))) (fun P => w (.inr (.inr P))) ha hb
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  linarith

theorem markCoord_zero_weight {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair)
    (w : PrivateMark α ι → ℤ) (hv : ∀ j, (∑ x, w x * markCoord pair x j)=0)
    (ht : (∑ x,w x)=0) (hsmall : (∑ x,|w x|)≤4) :
    ∀ x,w x=0 := by
  obtain ⟨ha,hb⟩ := markCoord_relation pair w hv
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type] at ht hsmall
  have h := weight_zero_small_relation pair hp hinj (fun i => w (.inl i))
    (fun P => w (.inr (.inl P))) (fun P => w (.inr (.inr P))) ha hb
    (by linarith) (by linarith)
  rintro (i | (P | P))
  · exact h.1 i
  · exact h.2.1 P
  · exact h.2.2 P

end ReflectedRepair

#print axioms ReflectedRepair.markCoord_abs_le_one
#print axioms ReflectedRepair.markCoord_relation
#print axioms ReflectedRepair.markCoord_charge
#print axioms ReflectedRepair.markCoord_zero_weight
