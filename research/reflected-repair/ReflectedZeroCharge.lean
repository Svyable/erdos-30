import ReflectedRadix
import ReflectedRepair
import ReflectedIndependentPairs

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
    simp only [markCoord] <;> (try split_ifs) <;> norm_num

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
    simp [Fintype.sum_sum_type, markCoord, mul_ite, Finset.sum_ite_eq'] at h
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

namespace ReflectedRepair
noncomputable def privateEncode {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α) (x : PrivateMark α ι) : ℤ :=
  radix (fun j => markCoord pair x ((Fintype.equivFin (α ⊕ ι)).symm j))

def pointWeight {κ : Type*} [DecidableEq κ] (x z : κ) : ℤ :=
  if z=x then 1 else 0
def fourWeight {κ : Type*} [DecidableEq κ] (a b c d : κ)
    (sa sb sc sd : ℤ) (z : κ) : ℤ :=
  sa*pointWeight a z+sb*pointWeight b z+sc*pointWeight c z+sd*pointWeight d z

theorem fourWeight_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b c d : κ) (sa sb sc sd : ℤ) :
    (∑ z,fourWeight a b c d sa sb sc sd z)=sa+sb+sc+sd := by
  simp [fourWeight,pointWeight,Finset.sum_add_distrib,mul_ite,Finset.sum_ite_eq']

theorem fourWeight_abs_sum_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (a b c d : κ) (sa sb sc sd : ℤ) :
    (∑ z,|fourWeight a b c d sa sb sc sd z|)≤|sa|+|sb|+|sc|+|sd| := by
  have hp (x : κ) (s : ℤ) : (∑ z, |s * pointWeight x z|)=|s| := by
    simp [pointWeight,mul_ite,apply_ite abs,Finset.sum_ite_eq']
  calc
    _ ≤ ∑ z, (|sa*pointWeight a z|+|sb*pointWeight b z|+
        |sc*pointWeight c z|+|sd*pointWeight d z|) := by
      apply Finset.sum_le_sum
      intro z _
      unfold fourWeight
      have h1 := abs_add_le (sa*pointWeight a z) (sb*pointWeight b z)
      have h2 := abs_add_le (sa*pointWeight a z+sb*pointWeight b z) (sc*pointWeight c z)
      have h3 := abs_add_le (sa*pointWeight a z+sb*pointWeight b z+sc*pointWeight c z)
        (sd*pointWeight d z)
      linarith
    _ = _ := by simp only [Finset.sum_add_distrib,hp]

theorem privateEncode_four_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (a b c d : PrivateMark α ι) (sa sb sc sd : ℤ)
    (ha : |sa|≤1) (hb : |sb|≤1) (hc : |sc|≤1) (hd : |sd|≤1)
    (he : sa*privateEncode pair a+sb*privateEncode pair b+
      sc*privateEncode pair c+sd*privateEncode pair d=0) :
    ∀ j, (∑ z, fourWeight a b c d sa sb sc sd z * markCoord pair z j)=0 := by
  classical
  have H := radix_four_relation
    (fun j => markCoord pair a ((Fintype.equivFin (α⊕ι)).symm j))
    (fun j => markCoord pair b ((Fintype.equivFin (α⊕ι)).symm j))
    (fun j => markCoord pair c ((Fintype.equivFin (α⊕ι)).symm j))
    (fun j => markCoord pair d ((Fintype.equivFin (α⊕ι)).symm j))
    (fun j => markCoord_abs_le_one pair a _) (fun j => markCoord_abs_le_one pair b _)
    (fun j => markCoord_abs_le_one pair c _) (fun j => markCoord_abs_le_one pair d _)
    sa sb sc sd ha hb hc hd he
  intro j
  have h := H (Fintype.equivFin (α⊕ι) j)
  simp at h
  simpa [fourWeight,pointWeight,add_mul,Finset.sum_add_distrib,mul_ite,ite_mul,
    Finset.sum_ite_eq',mul_assoc] using h

end ReflectedRepair

namespace ReflectedRepair

/-- A nonnegative relation with total weight four must use each mark
at most once. In particular it cannot be the collision of a doubled
reflection with an old pair. -/
theorem markCoord_weight_four_le_one {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (w : PrivateMark α ι → ℤ)
    (hv : ∀ j, (∑ x,w x * markCoord pair x j)=0)
    (hn : ∀ x, 0≤w x) (ht : (∑ x,w x)=4) :
    ∀ x,w x≤1 := by
  obtain ⟨ha,hb⟩ := markCoord_relation pair w hv
  have hch := markCoord_charge pair hp w hv
  rw [ht] at hch
  have hs : (∑ P,w (.inr (.inr P)))=1 := by omega
  have hm (P : ι) : w (.inr (.inr P))≤1 := by
    calc
      _ ≤ ∑ Q,w (.inr (.inr Q)) :=
        Finset.single_le_sum (fun Q _ => hn (.inr (.inr Q))) (Finset.mem_univ P)
      _ = 1 := hs
  rintro (i | (P | P))
  · rw [hb]
    calc
      _ ≤ ∑ Q,w (.inr (.inr Q)) := by
        apply Finset.sum_le_sum
        intro Q _
        split_ifs
        · exact le_rfl
        · exact hn _
      _ = 1 := hs
  · rw [ha]; exact hm P
  · exact hm P

end ReflectedRepair

#print axioms ReflectedRepair.fourWeight_sum
#print axioms ReflectedRepair.fourWeight_abs_sum_le
#print axioms ReflectedRepair.privateEncode_four_relation
#print axioms ReflectedRepair.markCoord_weight_four_le_one

namespace ReflectedRepair

/-- Opposite charge two is impossible in the concrete integer witness. -/
theorem privateEncode_charge_ne_two {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (a b c d : PrivateMark α ι) (sa sb sc sd : ℤ)
    (ha : |sa|≤1) (hb : |sb|≤1) (hc : |sc|≤1) (hd : |sd|≤1)
    (ht : sa+sb+sc+sd=2) :
    sa*privateEncode pair a+sb*privateEncode pair b+
      sc*privateEncode pair c+sd*privateEncode pair d≠0 := by
  intro he
  have hv := privateEncode_four_relation pair a b c d sa sb sc sd ha hb hc hd he
  have h := markCoord_charge pair hp _ hv
  rw [fourWeight_sum,ht] at h
  omega

theorem privateEncode_injective {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair) :
    Function.Injective (privateEncode pair) := by
  intro a b he
  have hv := privateEncode_four_relation pair a b a a 1 (-1) 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp [he])
  have hs : (∑ z,|fourWeight a b a a 1 (-1) 0 0 z|)≤4 :=
    (fourWeight_abs_sum_le a b a a 1 (-1) 0 0).trans (by norm_num)
  have hw := markCoord_zero_weight pair hp hinj _ hv (by rw [fourWeight_sum]; norm_num) hs
  by_contra hne
  have h := hw a
  simp [fourWeight,pointWeight,hne] at h

/-- Every old-old pair collision is trivial, even for repeated labels. -/
theorem privateEncode_sidon {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair) :
    Sidon (Set.range (privateEncode pair)) := by
  rintro _ _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩ ⟨d,rfl⟩ he
  have hv := privateEncode_four_relation pair a b c d 1 1 (-1) (-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hs : (∑ z,|fourWeight a b c d 1 1 (-1) (-1) z|)≤4 :=
    (fourWeight_abs_sum_le a b c d 1 1 (-1) (-1)).trans (by norm_num)
  have hw := markCoord_zero_weight pair hp hinj _ hv (by rw [fourWeight_sum]; norm_num) hs
  by_cases hac : a=c
  · subst c
    exact Or.inl ⟨rfl,by linarith⟩
  by_cases had : a=d
  · subst d
    exact Or.inr ⟨rfl,by linarith⟩
  have ha := hw a
  simp [fourWeight,pointWeight,hac,had] at ha
  split_ifs at ha <;> omega

/-- No old mark equals the negative of another old mark. -/
theorem privateEncode_neg_disjoint {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (a b : PrivateMark α ι) :
    -privateEncode pair a ≠ privateEncode pair b := by
  intro he
  exact privateEncode_charge_ne_two pair hp a b a a 1 1 0 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)

/-- A collision of two copies of the same reflected mark with an old
pair would give a nonnegative weight-four relation with a repeated mark. -/
theorem privateEncode_no_double {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (a b c : PrivateMark α ι) :
    -privateEncode pair a + -privateEncode pair a ≠
      privateEncode pair b+privateEncode pair c := by
  intro he
  have hv := privateEncode_four_relation pair a a b c 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hn : ∀ x, 0≤fourWeight a a b c 1 1 1 1 x := by
    intro x
    simp only [fourWeight,pointWeight,one_mul]
    split_ifs <;> norm_num
  have hw := markCoord_weight_four_le_one pair hp _ hv hn (by rw [fourWeight_sum]; norm_num) a
  simp only [fourWeight,pointWeight,one_mul] at hw
  split_ifs at hw <;> omega

end ReflectedRepair

#print axioms ReflectedRepair.privateEncode_charge_ne_two
#print axioms ReflectedRepair.privateEncode_injective
#print axioms ReflectedRepair.privateEncode_sidon
#print axioms ReflectedRepair.privateEncode_neg_disjoint
#print axioms ReflectedRepair.privateEncode_no_double

namespace ReflectedRepair

/-- Each individual reflection is safe in the actual integer construction,
including reflections of private auxiliary marks. -/
theorem privateEncode_single_safe {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair)
    (i : PrivateMark α ι) :
    Sidon (insert (-privateEncode pair i) (Set.range (privateEncode pair))) := by
  have hA := privateEncode_sidon pair hp hinj
  have hOne (p q r : PrivateMark α ι) :
      -privateEncode pair i+privateEncode pair p ≠
        privateEncode pair q+privateEncode pair r := by
    intro h
    exact privateEncode_charge_ne_two pair hp i q r p 1 1 1 (-1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith)
  have hd := privateEncode_neg_disjoint pair hp i
  have h₂ := privateEncode_no_double pair hp i
  intro a b c d ha hb hc heq h
  rcases Set.mem_insert_iff.mp ha with rfl | ⟨a',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp hb with rfl | ⟨b',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp hc with rfl | ⟨c',rfl⟩ <;>
    rcases Set.mem_insert_iff.mp heq with rfl | ⟨d',rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact False.elim (hd d' (by linarith))
  · exact False.elim (hd c' (by linarith))
  · exact False.elim (h₂ c' d' h)
  · exact False.elim (hd b' (by linarith))
  · exact Or.inl ⟨rfl,by linarith⟩
  · exact Or.inr ⟨rfl,by linarith⟩
  · exact False.elim (hOne b' c' d' h)
  · exact False.elim (hd a' (by linarith))
  · exact Or.inr ⟨by linarith,rfl⟩
  · exact Or.inl ⟨by linarith,rfl⟩
  · exact False.elim (hOne a' c' d' (by linarith))
  · exact False.elim (h₂ a' b' h.symm)
  · exact False.elim (hOne d' a' b' h.symm)
  · exact False.elim (hOne c' a' b' (by linarith))
  · exact hA ⟨a',rfl⟩ ⟨b',rfl⟩ ⟨c',rfl⟩ ⟨d',rfl⟩ h

end ReflectedRepair

#print axioms ReflectedRepair.privateEncode_single_safe

namespace ReflectedRepair

/-- The private pair realizes exactly the negative of its two vertex marks. -/
theorem privateEncode_pair_sum {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α) (P : ι)
    (i j : α) (hij : i≠j) (he : pair P={i,j}) :
    privateEncode pair (.inr (.inl P)) + privateEncode pair (.inr (.inr P)) =
      -(privateEncode pair (.inl i)+privateEncode pair (.inl j)) := by
  classical
  have hc (x : α ⊕ ι) :
      markCoord pair (.inr (.inl P)) x+markCoord pair (.inr (.inr P)) x+
        markCoord pair (.inl i) x+markCoord pair (.inl j) x=0 := by
    rcases x with x | Q
    · by_cases hi : i=x <;> by_cases hj : j=x
      · exact False.elim (hij (hi.trans hj.symm))
      · simp [markCoord,he,hi,hj,eq_comm]
      · simp [markCoord,he,hi,hj,eq_comm]
      · simp [markCoord,he,hi,hj,eq_comm]
    · by_cases hPQ : P=Q <;> simp [markCoord,hPQ]
  have hz : privateEncode pair (.inr (.inl P)) + privateEncode pair (.inr (.inr P)) +
      privateEncode pair (.inl i)+privateEncode pair (.inl j)=0 := by
    unfold privateEncode radix
    rw [←Finset.sum_add_distrib,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro x _
    rw [←add_mul,←add_mul,←add_mul,hc,zero_mul]
  linarith

end ReflectedRepair

#print axioms ReflectedRepair.privateEncode_pair_sum

open Finset
namespace ReflectedRepair

set_option maxHeartbeats 2000000 in
/-- The universal deletion bound is sharp for every positive number of
individually safe insertions, on genuine finite sets of integer marks.
No finite search or representation hypothesis is needed. -/
theorem universal_upper_sharp (k : ℕ) (hk : 0<k) :
    ∃ A I : Finset ℤ, I⊆A ∧ I.card=k ∧ Sidon (↑A : Set ℤ) ∧
      (∀ i ∈ (↑A : Set ℤ), Sidon (insert (-i) (↑A : Set ℤ))) ∧
      (∀ i ∈ (↑A : Set ℤ), -i ∉ (↑A : Set ℤ)) ∧
      (∀ D : Finset ℤ, Sidon (repaired 0 (↑I : Set ℤ) (↑(A \ D) : Set ℤ)) →
        k-1+k.choose 2≤D.card) ∧
      ∃ D : Finset ℤ, D⊆A ∧ D.card=k-1+k.choose 2 ∧
        Sidon (repaired 0 (↑I : Set ℤ) (↑(A \ D) : Set ℤ)) := by
  classical
  let PType := {P : Finset (Fin k) // P.card=2}
  let pair : PType → Finset (Fin k) := Subtype.val
  have hp (P : PType) : (pair P).card=2 := P.property
  have hinj : Function.Injective pair := fun _ _ h => Subtype.ext h
  let f := privateEncode pair
  have hf : Function.Injective f := privateEncode_injective pair hp hinj
  let v (i : Fin k) := f (.inl i)
  have hv : Function.Injective v := fun i j h => Sum.inl.inj (hf h)
  let A : Finset ℤ := univ.image f
  let I : Finset ℤ := univ.image v
  have hI : I⊆A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩
  have hc : I.card=k := by
    change (Finset.univ.image v).card=k
    rw [Finset.card_image_of_injective _ hv,Finset.card_univ,Fintype.card_fin]
  have hne : I.Nonempty := Finset.card_pos.mp (hc.symm ▸ hk)
  have hAset : (↑A : Set ℤ)=Set.range f := by
    ext x
    simp [A]
  have hA : Sidon (↑A : Set ℤ) := by
    rw [hAset]
    exact privateEncode_sidon pair hp hinj
  have hsafe : ∀ i ∈ (↑A : Set ℤ), Sidon (insert (-i) (↑A : Set ℤ)) := by
    intro x hx
    rw [hAset] at hx ⊢
    obtain ⟨i,rfl⟩ := hx
    exact privateEncode_single_safe pair hp hinj i
  have hdisj : ∀ i ∈ (↑A : Set ℤ), -i ∉ (↑A : Set ℤ) := by
    intro x hx hn
    rw [hAset] at hx hn
    obtain ⟨i,rfl⟩ := hx
    obtain ⟨j,hj⟩ := hn
    exact privateEncode_neg_disjoint pair hp i j hj.symm
  have hEx : ∀ K ∈ I.powersetCard 2, ∃ P : PType, (pair P).image v=K := by
    intro K hK
    obtain ⟨x,y,hxy,he⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hK).2
    have hx : x∈I := (Finset.mem_powersetCard.mp hK).1 (by rw [he]; simp)
    have hy : y∈I := (Finset.mem_powersetCard.mp hK).1 (by rw [he]; simp)
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
    have hij : i≠j := fun h => hxy (hi.symm.trans ((congrArg v h).trans hj))
    refine ⟨⟨{i,j},Finset.card_pair hij⟩,?_⟩
    change ({i,j} : Finset (Fin k)).image v=K
    simp [he,hi,hj]
  let pick (K : Finset ℤ) (hK : K∈I.powersetCard 2) : PType :=
    Classical.choose (hEx K hK)
  have hpick (K : Finset ℤ) (hK : K∈I.powersetCard 2) :
      (pair (pick K hK)).image v=K := Classical.choose_spec (hEx K hK)
  let aux (K : Finset ℤ) : Finset ℤ := if hK : K∈I.powersetCard 2 then
    {f (.inr (.inl (pick K hK))),f (.inr (.inr (pick K hK)))} else ∅
  have haux (K : Finset ℤ) (hK : K∈I.powersetCard 2) :
      aux K={f (.inr (.inl (pick K hK))),f (.inr (.inr (pick K hK)))} := by
    dsimp only [aux]
    rw [dite_eq_left hK]
  have hpair : ∀ K∈I.powersetCard 2, (aux K).card=2 ∧ aux K⊆A ∧
      Disjoint I (aux K) ∧ (∑ z∈aux K,z)=2*0-(∑ z∈K,z) := by
    intro K hK
    let P := pick K hK
    have hP : (pair P).image v=K := hpick K hK
    have hauxP : aux K={f (.inr (.inl P)), f (.inr (.inr P))} := haux K hK
    have hdiff : f (.inr (.inl P))≠f (.inr (.inr P)) := by
      intro h
      cases hf h
    rw [hauxP]
    refine ⟨Finset.card_pair hdiff,?_,?_,?_⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
    · apply Finset.disjoint_left.mpr
      intro x hx hy
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with h | h <;> cases hf h
    · obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp (hp P)
      have hK' : K={v i,v j} := by rw [←hP,he]; simp
      rw [Finset.sum_pair hdiff,hK',Finset.sum_pair (fun h => hij (hv h))]
      have h := privateEncode_pair_sum pair P i j hij he
      change f (.inr (.inl P))+f (.inr (.inr P))=2*0-(f (.inl i)+f (.inl j))
      linarith
  have hsep : ∀ K∈I.powersetCard 2, ∀ L∈I.powersetCard 2, K≠L →
      Disjoint (aux K) (aux L) := by
    intro K hK L hL hne
    rw [haux K hK,haux L hL]
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
    have hn : pick K hK≠pick L hL := fun h => hne
      ((hpick K hK).symm.trans ((congrArg (fun P => (pair P).image v) h).trans (hpick L hL)))
    rcases hx with rfl | rfl <;> rcases hy with he | he
    · exact hn (Sum.inl.inj (Sum.inr.inj (hf he)))
    · cases hf he
    · cases hf he
    · exact hn (Sum.inr.inj (Sum.inr.inj (hf he)))
  have hsafe0 : ∀ i∈(↑A:Set ℤ), Sidon (insert (0-i) (↑A:Set ℤ)) := by simpa using hsafe
  have hdisj0 : ∀ i∈(↑A:Set ℤ), 0-i ∉ (↑A:Set ℤ) := by simpa using hdisj
  refine ⟨A,I,hI,hc,hA,hsafe,hdisj,?_,?_⟩
  · intro D hD
    have h := independent_pair_lower 0 hI hA hsafe0 hdisj0 aux hpair hsep hD
    rwa [hc] at h
  · obtain ⟨D,hD,hs,hrep⟩ := independent_pair_exact 0 hI hne hA hsafe0 hdisj0 aux hpair hsep
    exact ⟨D,hD,hc ▸ hs,hrep⟩

end ReflectedRepair

#print axioms ReflectedRepair.universal_upper_sharp
