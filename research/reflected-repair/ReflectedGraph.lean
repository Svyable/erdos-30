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

open Finset
namespace ReflectedRepair

/-- Count deleted labels by the two disjoint types of old marks. -/
theorem privateGraph_deleted_count {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (J : Finset (PrivateMark α ι)) :
    (univ \ J).card =
      ((univ : Finset α).filter (fun i => Sum.inl i∉J)).card+
      ((univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∉J)).card := by
  classical
  let V := (univ : Finset α).filter (fun i => Sum.inl i∉J)
  let P := (univ : Finset (ι⊕ι)).filter (fun x => Sum.inr x∉J)
  have hV : Function.Injective (Sum.inl : α → PrivateMark α ι) := fun _ _ h => Sum.inl.inj h
  have hP : Function.Injective (Sum.inr : ι⊕ι → PrivateMark α ι) := fun _ _ h => Sum.inr.inj h
  have hd : Disjoint (V.image Sum.inl) (P.image Sum.inr) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,h⟩ := Finset.mem_image.mp hy
    cases h
  have he : V.image Sum.inl ∪ P.image Sum.inr=univ \ J := by
    ext x
    rcases x with a | b <;> simp [V,P]
  rw [←he,Finset.card_union_of_disjoint hd,Finset.card_image_of_injective _ hV,
    Finset.card_image_of_injective _ hP]

/-- Deleting private marks leaves exactly the complement of the
retained private-label set. -/
theorem privateGraph_private_deleted_count {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (J : Finset (PrivateMark α ι)) :
    ((univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∉J)).card+
      ((univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∈J)).card=2*Fintype.card ι := by
  classical
  let T := (univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∈J)
  have hu : (univ : Finset (ι⊕ι)) \ T =
      (univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∉J) := by
    ext p
    simp [T]
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  rw [hu,Finset.card_univ,Fintype.card_sum] at hc
  change _ + T.card = _
  omega

/-- Exact graph deletion tariff: twice the number of edges minus one,
plus the minimum vertex-cover cardinality. The cardinal in the conclusion
counts actual integer old marks, after applying the injective encoding. -/
theorem privateGraph_exact_tariff {α ι : Type*} [Fintype α] [Fintype ι] [Nonempty ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P, (pair P).card=2) (hinj : Function.Injective pair)
    (C : Finset α) (hC : ∀ P, ∃ i∈pair P, i∈C)
    (hmin : ∀ V : Finset α, (∀ P, ∃ i∈pair P, i∈V) → C.card≤V.card) :
    let f := privateEncode pair
    let I := Set.range (fun x : ι⊕ι => f (.inr x))
    (∀ J : Finset (PrivateMark α ι),
      Sidon (repaired 0 I (f '' (↑J : Set (PrivateMark α ι)))) →
        2*Fintype.card ι-1+C.card≤((univ \ J).image f).card) ∧
    ∃ J : Finset (PrivateMark α ι),
      Sidon (repaired 0 I (f '' (↑J : Set (PrivateMark α ι)))) ∧
      ((univ \ J).image f).card=2*Fintype.card ι-1+C.card := by
  classical
  dsimp only
  let f := privateEncode pair
  have hf : Function.Injective f := privateEncode_injective pair hp hinj
  constructor
  · intro J hJ
    obtain ⟨hcap,hcover⟩ := (privateGraph_repair_iff pair hp hinj J).mp hJ
    let V := (univ : Finset α).filter (fun i => Sum.inl i∉J)
    let T := (univ : Finset (ι⊕ι)).filter (fun p => Sum.inr p∈J)
    have hV : ∀ P, ∃ i∈pair P, i∈V := by
      intro P
      obtain ⟨i,hi,hn⟩ := hcover P
      exact ⟨i,hi,by simp [V,hn]⟩
    have hT : T.card≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hcap a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    have h3 := hmin V hV
    change (univ \ J).card=V.card+_ at h1
    change _ + T.card = _ at h2
    -- The two counts are complementary and the integer encoding is injective.
    rw [Finset.card_image_of_injective _ hf]
    change _≤(univ \ J).card
    omega
  · let p : ι := Classical.choice inferInstance
    let J : Finset (PrivateMark α ι) :=
      ((univ \ C).image Sum.inl) ∪ {Sum.inr (Sum.inl p)}
    have hV (i : α) : Sum.inl i∈J ↔ i∉C := by simp [J]
    have hP (q : ι⊕ι) : Sum.inr q∈J ↔ q=Sum.inl p := by simp [J]
    have hsafe : Sidon (repaired 0 (Set.range (fun x : ι⊕ι => f (.inr x)))
        (f '' (↑J : Set (PrivateMark α ι)))) := by
      apply (privateGraph_repair_iff pair hp hinj J).mpr
      constructor
      · intro a b ha hb
        exact (hP a).mp ha |>.trans ((hP b).mp hb).symm
      · intro P
        obtain ⟨i,hi,hiC⟩ := hC P
        exact ⟨i,hi,fun h => (hV i).mp h hiC⟩
    refine ⟨J,hsafe,?_⟩
    rw [Finset.card_image_of_injective _ hf]
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    have hv : ((univ : Finset α).filter (fun i => Sum.inl i∉J))=C := by
      ext i
      simp [hV]
    have ht : ((univ : Finset (ι⊕ι)).filter (fun q => Sum.inr q∈J))={Sum.inl p} := by
      ext q
      simp [hP]
    rw [hv] at h1
    rw [ht,Finset.card_singleton] at h2
    omega

end ReflectedRepair

#print axioms ReflectedRepair.privateGraph_deleted_count
#print axioms ReflectedRepair.privateGraph_private_deleted_count
#print axioms ReflectedRepair.privateGraph_exact_tariff
