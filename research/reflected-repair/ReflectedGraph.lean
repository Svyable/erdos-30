import ReflectedZeroCharge

open scoped BigOperators
namespace ReflectedRepair

/-- Every nonnegative weight-four relation in the private-pair lattice
is a single edge quartet. Unlike an upper bound on the coefficients,
this identifies the entire support and all four multiplicities. -/
theorem markCoord_weight_four_classify {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (w : PrivateMark α ι → ℤ)
    (hv : ∀ j, (∑ x,w x * markCoord pair x j)=0)
    (hn : ∀ x, 0≤w x) (ht : (∑ x,w x)=4) :
    ∃ P : ι,
      (∀ Q, w (.inr (.inl Q))=if Q=P then 1 else 0) ∧
      (∀ Q, w (.inr (.inr Q))=if Q=P then 1 else 0) ∧
      (∀ i, w (.inl i)=if i∈pair P then 1 else 0) := by
  classical
  obtain ⟨ha,hb⟩ := markCoord_relation pair w hv
  have hch := markCoord_charge pair hp w hv
  rw [ht] at hch
  have hsum : (∑ Q,w (.inr (.inr Q)))=1 := by omega
  have hEx : ∃ P, w (.inr (.inr P))≠0 := by
    by_contra! hz
    simp only [hz,Finset.sum_const_zero] at hsum
    omega
  obtain ⟨P,hP⟩ := hEx
  have hcap := markCoord_weight_four_le_one pair hp w hv hn ht
  have hP1 : w (.inr (.inr P))=1 := by
    have h1 := hn (.inr (.inr P))
    have h2 := hcap (.inr (.inr P))
    omega
  have hm (Q : ι) : w (.inr (.inr Q))=if Q=P then 1 else 0 := by
    by_cases hQP : Q=P
    · subst Q
      simp [hP1]
    · have hle : w (.inr (.inr P))+w (.inr (.inr Q))≤∑ R,w (.inr (.inr R)) :=
        Finset.add_le_sum (fun R _ => hn (.inr (.inr R))) (Finset.mem_univ P)
          (Finset.mem_univ Q) hQP.symm
      have hnon := hn (.inr (.inr Q))
      rw [hP1,hsum] at hle
      rw [ite_eq_right hQP]
      omega
  refine ⟨P,fun Q => (ha Q).trans (hm Q),hm,?_⟩
  intro i
  rw [hb]
  rw [Finset.sum_eq_single P]
  · rw [hP1]
    split_ifs <;> rfl
  · intro Q _ hQP
    rw [hm Q,ite_eq_right hQP]
    split_ifs <;> rfl
  · simp

/-- An exact integer zero-sum quartet has the same multiplicities as
the vertex and auxiliary marks of one graph edge. -/
theorem privateEncode_zero_four_classify {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (a b c d : PrivateMark α ι)
    (he : privateEncode pair a+privateEncode pair b+privateEncode pair c+
      privateEncode pair d=0) :
    ∃ P : ι,
      (∀ Q, fourWeight a b c d 1 1 1 1 (.inr (.inl Q))=if Q=P then 1 else 0) ∧
      (∀ Q, fourWeight a b c d 1 1 1 1 (.inr (.inr Q))=if Q=P then 1 else 0) ∧
      (∀ i, fourWeight a b c d 1 1 1 1 (.inl i)=if i∈pair P then 1 else 0) := by
  have hv := privateEncode_four_relation pair a b c d 1 1 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simpa using he)
  have hn : ∀ x, 0≤fourWeight a b c d 1 1 1 1 x := by
    intro x
    simp only [fourWeight,pointWeight,one_mul]
    split_ifs <;> norm_num
  exact markCoord_weight_four_classify pair hp _ hv hn (by rw [fourWeight_sum]; norm_num)

end ReflectedRepair

#print axioms ReflectedRepair.markCoord_weight_four_classify
#print axioms ReflectedRepair.privateEncode_zero_four_classify

namespace ReflectedRepair

/-- With all private edge marks reflected, feasibility is exactly the
shared-index constraint plus vertex-cover feasibility on deleted vertex
marks. This realizes an arbitrary finite simple graph's vertex-cover
constraints on actual Sidon integer marks. -/
theorem privateGraph_repair_iff {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair)
    (J : Finset (PrivateMark α ι)) :
    Sidon (repaired 0
      (Set.range (fun x : ι⊕ι => privateEncode pair (.inr x)))
      ((privateEncode pair) '' (↑J : Set (PrivateMark α ι)))) ↔
    (∀ a b : ι⊕ι, Sum.inr a∈J → Sum.inr b∈J → a=b) ∧
    (∀ P, ∃ i∈pair P, Sum.inl i∉J) := by
  classical
  let f := privateEncode pair
  have hf : Function.Injective f := privateEncode_injective pair hp hinj
  have hA : Sidon (Set.range f) := privateEncode_sidon pair hp hinj
  have hI : Set.range (fun x : ι⊕ι => f (.inr x)) ⊆ Set.range f := by
    rintro x ⟨p,rfl⟩
    exact ⟨.inr p,rfl⟩
  have hJ : f '' (↑J : Set (PrivateMark α ι)) ⊆ Set.range f := by
    rintro x ⟨p,_,rfl⟩
    exact ⟨p,rfl⟩
  have hs : ∀ i∈Set.range f, Sidon (insert (0-i) (Set.range f)) := by
    rintro x ⟨p,rfl⟩
    simpa [f] using privateEncode_single_safe pair hp hinj p
  have hd : ∀ i∈Set.range f, 0-i∉Set.range f := by
    rintro x ⟨p,rfl⟩ ⟨q,hq⟩
    exact privateEncode_neg_disjoint pair hp p q (by simpa [f] using hq.symm)
  change Sidon (repaired 0 (Set.range (fun x : ι⊕ι => f (.inr x)))
    (f '' (↑J : Set (PrivateMark α ι)))) ↔ _
  rw [repair_iff 0 hA hI hJ hs hd]
  constructor
  · rintro ⟨hcap,hcross⟩
    constructor
    · intro a b ha hb
      have h := hcap (f (.inr a)) ⟨a,rfl⟩ ⟨.inr a,ha,rfl⟩
        (f (.inr b)) ⟨b,rfl⟩ ⟨.inr b,hb,rfl⟩
      exact Sum.inr.inj (hf h)
    · intro P
      by_contra! hnone
      obtain ⟨i,j,hij,hijset⟩ := Finset.card_eq_two.mp (hp P)
      have hi : i∈pair P := by rw [hijset]; simp
      have hj : j∈pair P := by rw [hijset]; simp
      have h := privateEncode_pair_sum pair P i j hij hijset
      exact hcross (f (.inr (.inl P))) ⟨.inl P,rfl⟩ (f (.inr (.inr P))) ⟨.inr P,rfl⟩
        (f (.inl i)) ⟨.inl i,hnone i hi,rfl⟩ (f (.inl j)) ⟨.inl j,hnone j hj,rfl⟩
        (by dsimp [f] at h ⊢; linarith)
  · rintro ⟨hcap,hcover⟩
    constructor
    · rintro x ⟨a,rfl⟩ ⟨a',ha',haeq⟩ y ⟨b,rfl⟩ ⟨b',hb',hbeq⟩
      have ha : Sum.inr a∈J := (hf haeq) ▸ ha'
      have hb : Sum.inr b∈J := (hf hbeq) ▸ hb'
      exact congrArg (fun z : ι⊕ι => f (.inr z)) (hcap a b ha hb)
    · rintro x ⟨a,rfl⟩ y ⟨b,rfl⟩ z ⟨c,hc,rfl⟩ w ⟨d,hd,rfl⟩ h
      have he : f (.inr a)+f (.inr b)+f c+f d=0 := by linarith
      obtain ⟨P,_,_,hP⟩ := privateEncode_zero_four_classify pair hp (.inr a) (.inr b) c d he
      obtain ⟨i,hi,hn⟩ := hcover P
      have hw := hP i
      rw [ite_eq_left hi] at hw
      have hci : Sum.inl i≠c := fun he => hn (he.symm ▸ hc)
      have hdi : Sum.inl i≠d := fun he => hn (he.symm ▸ hd)
      simp [fourWeight,pointWeight,hci,hdi] at hw

end ReflectedRepair

#print axioms ReflectedRepair.privateGraph_repair_iff
