import ReflectedConflictGraph

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- A linear family of triples on at most five vertices has a vertex
incident to at most one triple. The divisibility by three is load-bearing
at five vertices. -/
theorem linearTriple_low_degree {α : Type*} [DecidableEq α]
    (I : Finset α) (T : Finset (Finset α)) (hI : I.Nonempty) (hsmall : I.card≤5)
    (ht : ∀ K∈T,K⊆I ∧ K.card=3)
    (hd : (↑T : Set (Finset α)).PairwiseDisjoint (fun K=>K.powersetCard 2)) :
    ∃ s∈I, (T.filter (fun K=>s∈K)).card≤1 := by
  classical
  have hsub : T.biUnion (fun K=>K.powersetCard 2)⊆I.powersetCard 2 := by
    intro P hP
    obtain ⟨K,hK,hP⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPK,hc⟩ := Finset.mem_powersetCard.mp hP
    exact Finset.mem_powersetCard.mpr ⟨hPK.trans (ht K hK).1,hc⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hd,Finset.card_powersetCard] at hc
  have hp : (∑ K∈T,(K.powersetCard 2).card)=3*T.card := by
    calc
      _ = ∑ _K∈T,3 := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [Finset.card_powersetCard,(ht K hK).2]
        decide
      _ = _ := by simp [mul_comm]
  rw [hp] at hc
  by_contra hn
  push Not at hn
  have hsum : (∑ s∈I,(T.filter (fun K=>s∈K)).card)=3*T.card := by
    calc
      _ = ∑ s∈I,∑ K∈T,if s∈K then 1 else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        rw [←Finset.sum_filter]
        simp
      _ = ∑ K∈T,∑ s∈I,if s∈K then 1 else 0 := Finset.sum_comm
      _ = ∑ _K∈T,3 := by
        apply Finset.sum_congr rfl
        intro K hK
        rw [←Finset.sum_filter]
        have he : I.filter (fun s=>s∈K)=K := by
          ext s
          simp only [Finset.mem_filter]
          exact ⟨And.right, fun hs=>⟨(ht K hK).1 hs,hs⟩⟩
        rw [he]
        simp [(ht K hK).2]
      _ = _ := by simp [mul_comm]
  have hlow : 2*I.card≤3*T.card := by
    calc
      _ = ∑ _s∈I,2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun s hs=>by have := hn s hs; omega)
      _ = _ := hsum
  have hpos := Finset.card_pos.mpr hI
  have hcases : I.card=1 ∨ I.card=2 ∨ I.card=3 ∨ I.card=4 ∨ I.card=5 := by omega
  rcases hcases with he|he|he|he|he
  · rw [he] at hc hlow
    change 3*T.card≤0 at hc
    change 2≤3*T.card at hlow
    omega
  · rw [he] at hc hlow
    change 3*T.card≤1 at hc
    change 4≤3*T.card at hlow
    omega
  · rw [he] at hc hlow
    change 3*T.card≤3 at hc
    change 6≤3*T.card at hlow
    omega
  · rw [he] at hc hlow
    change 3*T.card≤6 at hc
    change 8≤3*T.card at hlow
    omega
  · rw [he] at hc hlow
    change 3*T.card≤10 at hc
    change 10≤3*T.card at hlow
    omega

/-- A selected triple is labelled by its unique complementary old mark. -/
def tripleLabel (t : ℤ) (K : Finset ℤ) : ℤ :=
  2*t-K.sum id

def repairTriples (t : ℤ) (A I : Finset ℤ) : Finset (Finset ℤ) :=
  (I.powersetCard 3).filter (fun K=>tripleLabel t K∈A\I)

theorem repairTriples_mem {t : ℤ} {A I K : Finset ℤ} (h : K∈repairTriples t A I) :
    K⊆I ∧ K.card=3 ∧ tripleLabel t K∈A\I := by
  obtain ⟨hK,hb⟩ := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_powersetCard.mp hK).1,(Finset.mem_powersetCard.mp hK).2,hb⟩

/-- Pair-sum uniqueness forbids two distinct labelled triples sharing
two selected old marks. -/
theorem repairTriples_linear (t : ℤ) {A I : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hI : I⊆A) :
    (↑(repairTriples t A I) : Set (Finset ℤ)).PairwiseDisjoint
      (fun K=>K.powersetCard 2) := by
  classical
  intro K hK L hL hne
  apply Finset.disjoint_left.mpr
  intro P hPK hPL
  obtain ⟨hKI,hKc,hKb⟩ := repairTriples_mem hK
  obtain ⟨hLI,hLc,hLb⟩ := repairTriples_mem hL
  obtain ⟨hPK,hPc⟩ := Finset.mem_powersetCard.mp hPK
  obtain ⟨hPL,_⟩ := Finset.mem_powersetCard.mp hPL
  have h1 : (K\P).card=1 := by rw [Finset.card_sdiff_of_subset hPK,hKc,hPc]
  have h2 : (L\P).card=1 := by rw [Finset.card_sdiff_of_subset hPL,hLc,hPc]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp h1
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp h2
  have haK : a∈K := (Finset.mem_sdiff.mp (by rw [ha]; exact Finset.mem_singleton_self _)).1
  have hbL : b∈L := (Finset.mem_sdiff.mp (by rw [hb]; exact Finset.mem_singleton_self _)).1
  have hsumK : K.sum id=P.sum id+a := by
    have hh := Finset.sum_sdiff (f:=id) hPK
    rw [ha,Finset.sum_singleton] at hh
    simpa [add_comm] using hh.symm
  have hsumL : L.sum id=P.sum id+b := by
    have hh := Finset.sum_sdiff (f:=id) hPL
    rw [hb,Finset.sum_singleton] at hh
    simpa [add_comm] using hh.symm
  have he : a+tripleLabel t K=b+tripleLabel t L := by unfold tripleLabel; omega
  have hm := hA (hI (hKI haK)) (Finset.mem_sdiff.mp hKb).1
    (hI (hLI hbL)) (Finset.mem_sdiff.mp hLb).1 he
  rcases hm with ⟨hab,_⟩ | ⟨hab,_⟩
  · apply hne
    rw [←Finset.sdiff_union_of_subset hPK,←Finset.sdiff_union_of_subset hPL,ha,hb,hab]
  · exact (Finset.mem_sdiff.mp hLb).2 (hab ▸ hKI haK)

/-- A doubled reflection can never equal an old pair when every individual
reflection is safe and lies outside the old set. -/
theorem single_double_no (t : ℤ) {A : Set ℤ}
    (hsafe : ∀ i∈A,Sidon (insert (t-i) A)) (hd : ∀ i∈A,t-i∉A)
    {i p q : ℤ} (hi : i∈A) (hp : p∈A) (hq : q∈A) :
    (t-i)+(t-i)≠p+q := by
  intro he
  have hm := hsafe i hi (a:=t-i) (b:=t-i) (c:=p) (d:=q)
    (Set.mem_insert_iff.mpr (Or.inl rfl)) (Set.mem_insert_iff.mpr (Or.inl rfl))
    (Set.mem_insert_iff.mpr (Or.inr hp)) (Set.mem_insert_iff.mpr (Or.inr hq)) he
  rcases hm with ⟨h,_⟩|⟨h,_⟩
  · exact hd i hi (h.symm ▸ hp)
  · exact hd i hi (h.symm ▸ hq)

noncomputable def crossNeighbors (t : ℤ) (A I : Finset ℤ) (s : ℤ) : Finset ℤ := by
  classical
  exact (A\I).filter (fun b=>repairConflict t (↑I : Set ℤ) s b)

theorem crossNeighbor_triple (t : ℤ) {A I : Finset ℤ} (hI : I⊆A)
    (hsafe : ∀ i∈(↑A : Set ℤ),Sidon (insert (t-i) (↑A : Set ℤ)))
    (hd : ∀ i∈(↑A : Set ℤ),t-i∉(↑A : Set ℤ))
    {s b : ℤ} (hs : s∈I) (hb : b∈crossNeighbors t A I s) :
    ∃ K∈repairTriples t A I,s∈K ∧ tripleLabel t K=b := by
  classical
  obtain ⟨hbO,hconf⟩ := Finset.mem_filter.mp hb
  have hbA := (Finset.mem_sdiff.mp hbO).1
  have hbI := (Finset.mem_sdiff.mp hbO).2
  obtain ⟨_,hc⟩ := hconf
  rcases hc with ⟨_,hb'⟩ | ⟨i,hi,k,hk,he⟩
  · exact False.elim (hbI hb')
  have hik : i≠k := by
    intro heq
    subst k
    exact single_double_no t hsafe hd (hI hi) (hI hs) hbA he
  have hsi : s≠i := by
    intro heq
    subst i
    exact single_double_no t hsafe hd (hI hs) (hI hk) hbA (by omega)
  have hsk : s≠k := by
    intro heq
    subst k
    exact single_double_no t hsafe hd (hI hs) (hI hi) hbA (by omega)
  let K : Finset ℤ := {s,i,k}
  have hcK : K.card=3 := Finset.card_eq_three.mpr ⟨s,i,k,hsi,hsk,hik,rfl⟩
  have hKI : K⊆I := by
    intro x hx
    simp only [K,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with h|h|h
    · exact h.symm ▸ hs
    · exact h.symm ▸ hi
    · exact h.symm ▸ hk
  have hl : tripleLabel t K=b := by
    simp [tripleLabel,K,hsi,hsk,hik]
    omega
  exact ⟨K,Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hKI,hcK⟩,hl.symm ▸ hbO⟩,
    by simp [K],hl⟩

/-- Five is the universal survivor-safe threshold. -/
theorem crossNeighbor_low_degree (t : ℤ) {A I : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hI : I⊆A) (hne : I.Nonempty) (hsmall : I.card≤5)
    (hsafe : ∀ i∈(↑A : Set ℤ),Sidon (insert (t-i) (↑A : Set ℤ)))
    (hd : ∀ i∈(↑A : Set ℤ),t-i∉(↑A : Set ℤ)) :
    ∃ s∈I,(crossNeighbors t A I s).card≤1 := by
  classical
  obtain ⟨s,hs,hdeg⟩ := linearTriple_low_degree I (repairTriples t A I) hne hsmall
    (fun K hK=>⟨(repairTriples_mem hK).1,(repairTriples_mem hK).2.1⟩)
    (repairTriples_linear t hA hI)
  refine ⟨s,hs,?_⟩
  have hsub : crossNeighbors t A I s ⊆
      ((repairTriples t A I).filter (fun K=>s∈K)).image (tripleLabel t) := by
    intro b hb
    obtain ⟨K,hK,hsK,he⟩ := crossNeighbor_triple t hI hsafe hd hs hb
    exact Finset.mem_image.mpr ⟨K,Finset.mem_filter.mpr ⟨hK,hsK⟩,he⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hdeg)

/-- Any feasible retained set may be changed, without reducing its size,
to one with a selected old mark surviving, through five mirrors. -/
theorem repair_keep_one_le_five (t : ℤ) {A I J : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hI : I⊆A) (hJ : J⊆A)
    (hne : I.Nonempty) (hsmall : I.card≤5)
    (hsafe : ∀ i∈(↑A : Set ℤ),Sidon (insert (t-i) (↑A : Set ℤ)))
    (hd : ∀ i∈(↑A : Set ℤ),t-i∉(↑A : Set ℤ))
    (hrep : Sidon (repaired t (↑I : Set ℤ) (↑J : Set ℤ))) :
    ∃ J' : Finset ℤ,J'⊆A ∧ J.card≤J'.card ∧ (I∩J').Nonempty ∧
      Sidon (repaired t (↑I : Set ℤ) (↑J' : Set ℤ)) := by
  classical
  by_cases h : (I∩J).Nonempty
  · exact ⟨J,hJ,le_rfl,h,hrep⟩
  obtain ⟨s,hs,hN⟩ := crossNeighbor_low_degree t hA hI hne hsmall hsafe hd
  let N := crossNeighbors t A I s
  let J' := insert s (J\N)
  have hsJ : s∉J := fun hj=>h ⟨s,Finset.mem_inter.mpr ⟨hs,hj⟩⟩
  have hJ' : J'⊆A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hI hs
    · exact hJ (Finset.mem_sdiff.mp hx).1
  have hc : J.card≤J'.card := by
    have hsN := Finset.card_sdiff_add_card_inter J N
    have hi : (J∩N).card≤N.card := Finset.card_le_card (Finset.inter_subset_right)
    have hsi : s∉J\N := fun he=>hsJ (Finset.mem_sdiff.mp he).1
    change J.card≤(insert s (J\N)).card
    rw [Finset.card_insert_of_notMem hsi]
    change N.card≤1 at hN
    omega
  have hfree := (repair_iff_conflict_free t (A:=↑A) (I:=↑I) (J:=↑J) hA
    (by simpa only [Finset.coe_subset] using hI) (by simpa only [Finset.coe_subset] using hJ)
    hsafe hd).mp hrep
  refine ⟨J',hJ',hc,⟨s,Finset.mem_inter.mpr ⟨hs,Finset.mem_insert_self _ _⟩⟩,?_⟩
  apply (repair_iff_conflict_free t (A:=↑A) (I:=↑I) (J:=↑J') hA
    (by simpa only [Finset.coe_subset] using hI) (by simpa only [Finset.coe_subset] using hJ')
    hsafe hd).mpr
  have hx (b : ℤ) (hb : b∈J\N) : ¬repairConflict t (↑I : Set ℤ) s b := by
    intro hbconf
    have hbi : b∉I := fun hbi=>h ⟨b,Finset.mem_inter.mpr ⟨hbi,(Finset.mem_sdiff.mp hb).1⟩⟩
    exact (Finset.mem_sdiff.mp hb).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hJ (Finset.mem_sdiff.mp hb).1,hbi⟩,hbconf⟩)
  intro p hp q hq
  rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
  · exact fun he=>he.1 rfl
  · exact hx q hq
  · exact fun he=>hx p hp ((repairConflict_symm t (↑I : Set ℤ) p _).mp he)
  · exact hfree p (Finset.mem_sdiff.mp hp).1 q (Finset.mem_sdiff.mp hq).1

end ReflectedRepair

#print axioms ReflectedRepair.linearTriple_low_degree
#print axioms ReflectedRepair.repairTriples_linear
#print axioms ReflectedRepair.single_double_no
#print axioms ReflectedRepair.crossNeighbor_triple
#print axioms ReflectedRepair.crossNeighbor_low_degree
#print axioms ReflectedRepair.repair_keep_one_le_five


namespace ReflectedRepair

def sidonFin (S : Finset ℤ) : Prop :=
  ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,a+b=c+d → PairMatch a b c d

instance (S : Finset ℤ) : Decidable (sidonFin S) := by
  unfold sidonFin PairMatch
  infer_instance

theorem sidonFin_iff (S : Finset ℤ) : sidonFin S ↔ Sidon (↑S : Set ℤ) := by
  constructor
  · intro h a b c d ha hb hc hd he
    exact h a ha b hb c hc d hd he
  · intro h a ha b hb c hc d hd he
    exact h ha hb hc hd he

def conflictFin (t : ℤ) (I : Finset ℤ) (p q : ℤ) : Prop :=
  p≠q ∧ ((p∈I ∧ q∈I) ∨ ∃ i∈I,∃ k∈I,(t-i)+(t-k)=p+q)

instance (t : ℤ) (I : Finset ℤ) (p q : ℤ) : Decidable (conflictFin t I p q) := by
  unfold conflictFin
  infer_instance

theorem conflictFin_iff (t : ℤ) (I : Finset ℤ) (p q : ℤ) :
    conflictFin t I p q ↔ repairConflict t (↑I : Set ℤ) p q := Iff.rfl

def sixSelected : Finset ℤ := {32,49,11,45,50,43}
def sixOutside : Finset ℤ := {-92,-127,-137,-104}
def sixOld : Finset ℤ := sixSelected ∪ sixOutside

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixOld_sidon : Sidon (↑sixOld : Set ℤ) :=
  (sidonFin_iff _).mp (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sixOld_single_safe :
    ∀ i∈(↑sixOld : Set ℤ),Sidon (insert (0-i) (↑sixOld : Set ℤ)) := by
  have h : ∀ i∈sixOld,sidonFin (insert (0-i) sixOld) := by decide +kernel
  intro i hi
  simpa only [Finset.coe_insert] using (sidonFin_iff _).mp (h i hi)

theorem sixOld_disjoint :
    ∀ i∈(↑sixOld : Set ℤ),0-i∉(↑sixOld : Set ℤ) := by
  have h : ∀ i∈sixOld,0-i∉sixOld := by decide +kernel
  exact h

theorem sixSelected_two_neighbors :
    ∀ s∈sixSelected,∃ b∈sixOutside,∃ c∈sixOutside,
      b≠c ∧ conflictFin 0 sixSelected s b ∧ conflictFin 0 sixSelected s c := by
  decide +kernel

/-- Exact sharpness on this genuine globally safe ten-mark Sidon instance.
The maximal retained size is four; any retained selected old mark lowers
it to at most three. -/
theorem six_survivor_upper (J : Finset ℤ) (hJ : J⊆sixOld)
    (hrep : Sidon (repaired 0 (↑sixSelected : Set ℤ) (↑J : Set ℤ))) :
    J.card≤4 ∧ ((J∩sixSelected).Nonempty → J.card≤3) := by
  classical
  have hI : sixSelected⊆sixOld := Finset.subset_union_left
  have hfree := (repair_iff_conflict_free 0 (A:=↑sixOld) (I:=↑sixSelected) (J:=↑J)
    sixOld_sidon (by simpa only [Finset.coe_subset] using hI)
    (by simpa only [Finset.coe_subset] using hJ) sixOld_single_safe sixOld_disjoint).mp hrep
  let X := J∩sixSelected
  let Y := J∩sixOutside
  have hd : Disjoint sixSelected sixOutside := by decide +kernel
  have hXY : Disjoint X Y := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2
  have hU : X∪Y=J := by
    ext x
    simp only [X,Y,Finset.mem_union,Finset.mem_inter]
    constructor
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
    · intro hx
      have h := Finset.mem_union.mp (hJ hx)
      exact h.elim (fun h=>Or.inl ⟨hx,h⟩) (fun h=>Or.inr ⟨hx,h⟩)
  have hsum := Finset.card_union_of_disjoint hXY
  rw [hU] at hsum
  have hX : X.card≤1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    by_contra hne
    exact hfree p (Finset.mem_inter.mp hp).1 q (Finset.mem_inter.mp hq).1
      ⟨hne,Or.inl ⟨(Finset.mem_inter.mp hp).2,(Finset.mem_inter.mp hq).2⟩⟩
  have hOc : sixOutside.card=4 := by decide
  have hY : Y.card≤4 := (Finset.card_le_card (Finset.inter_subset_right)).trans (by rw [hOc])
  have hs : X.Nonempty → J.card≤3 := by
    intro h
    obtain ⟨s,hs⟩ := h
    obtain ⟨b,hb,c,hc,hbc,h1,h2⟩ := sixSelected_two_neighbors s (Finset.mem_inter.mp hs).2
    have hbJ : b∉J := fun h=>hfree s (Finset.mem_inter.mp hs).1 b h ((conflictFin_iff _ _ _ _).mp h1)
    have hcJ : c∉J := fun h=>hfree s (Finset.mem_inter.mp hs).1 c h ((conflictFin_iff _ _ _ _).mp h2)
    have hsub : Y⊆sixOutside\{b,c} := by
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hx).2,by
        simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
        exact ⟨fun e=>hbJ (e ▸ (Finset.mem_inter.mp hx).1),fun e=>hcJ (e ▸ (Finset.mem_inter.mp hx).1)⟩⟩
    have hp : ({b,c}:Finset ℤ)⊆sixOutside := by
      intro x hx
      rcases Finset.mem_insert.mp hx with h|h
      · exact h.symm ▸ hb
      · exact (Finset.mem_singleton.mp h).symm ▸ hc
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hp,hOc,Finset.card_pair hbc] at hle
    omega
  constructor
  · by_cases h : X.Nonempty
    · exact (hs h).trans (by decide)
    · have h0 : X.card=0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      omega
  · exact hs

def sixRetained : Finset ℤ := {32,-137,-104}

theorem repairedFin_eq (t : ℤ) (I J : Finset ℤ) :
    (↑(J∪I.image (fun x=>t-x)) : Set ℤ)=repaired t (↑I : Set ℤ) (↑J : Set ℤ) := by
  simp [repaired,reflect]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem six_survivor_attainment :
    sixOutside⊆sixOld ∧ sixOutside.card=4 ∧
      Sidon (repaired 0 (↑sixSelected : Set ℤ) (↑sixOutside : Set ℤ)) ∧
    sixRetained⊆sixOld ∧ sixRetained.card=3 ∧ (sixRetained∩sixSelected).Nonempty ∧
      Sidon (repaired 0 (↑sixSelected : Set ℤ) (↑sixRetained : Set ℤ)) := by
  have h0 : sidonFin (sixOutside∪sixSelected.image (fun x=>0-x)) := by decide +kernel
  have h1 : sidonFin (sixRetained∪sixSelected.image (fun x=>0-x)) := by decide +kernel
  refine ⟨by decide,by decide,?_,by decide,by decide,by decide,?_⟩
  · rw [←repairedFin_eq]
    exact (sidonFin_iff _).mp h0
  · rw [←repairedFin_eq]
    exact (sidonFin_iff _).mp h1

end ReflectedRepair

#print axioms ReflectedRepair.sixOld_sidon
#print axioms ReflectedRepair.sixOld_single_safe
#print axioms ReflectedRepair.sixOld_disjoint
#print axioms ReflectedRepair.sixSelected_two_neighbors
#print axioms ReflectedRepair.six_survivor_upper
#print axioms ReflectedRepair.six_survivor_attainment
