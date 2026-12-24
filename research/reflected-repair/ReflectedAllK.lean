import ReflectedTripleThreshold

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- Exact ceiling for the minimum degree in a linear triple family. -/
def tripleDegreeCap (k : ℕ) : ℕ :=
  if k%6=4 ∨ k%6=5 then (k-1)/2-1 else (k-1)/2

theorem linearTriple_degree_bound {α : Type*} [DecidableEq α]
    (I : Finset α) (T : Finset (Finset α))
    (ht : ∀ K∈T,K⊆I ∧ K.card=3)
    (hd : (↑T : Set (Finset α)).PairwiseDisjoint (fun K=>K.powersetCard 2))
    (s : α) (hs : s∈I) :
    (T.filter (fun K=>s∈K)).card≤(I.card-1)/2 := by
  classical
  let S := T.filter (fun K=>s∈K)
  have hdisj : (↑S : Set (Finset α)).PairwiseDisjoint (fun K=>K.erase s) := by
    intro K hK L hL hne
    have hk := Finset.mem_filter.mp (show K∈S from hK)
    have hl := Finset.mem_filter.mp (show L∈S from hL)
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hxne,hxK⟩ := Finset.mem_erase.mp hx
    obtain ⟨_,hxL⟩ := Finset.mem_erase.mp hy
    have hc : ({s,x}:Finset α).card=2 := Finset.card_pair hxne.symm
    have hk2 : ({s,x}:Finset α)∈K.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff,hk.2,hxK],hc⟩
    have hl2 : ({s,x}:Finset α)∈L.powersetCard 2 := Finset.mem_powersetCard.mpr
      ⟨by simp [Finset.insert_subset_iff,hl.2,hxL],hc⟩
    exact (Finset.disjoint_left.mp (hd hk.1 hl.1 hne)) hk2 hl2
  have hsub : S.biUnion (fun K=>K.erase s)⊆I.erase s := by
    intro x hx
    obtain ⟨K,hK,hxK⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hxn,hxK⟩ := Finset.mem_erase.mp hxK
    exact Finset.mem_erase.mpr ⟨hxn,(ht K (Finset.mem_filter.mp hK).1).1 hxK⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj,Finset.card_erase_of_mem hs] at hc
  have hsum : (∑ K∈S,(K.erase s).card)=2*S.card := by
    calc
      _ = ∑ _K∈S,2 := by
        apply Finset.sum_congr rfl
        intro K hK
        obtain ⟨hKT,hsK⟩ := Finset.mem_filter.mp hK
        rw [Finset.card_erase_of_mem hsK,(ht K hKT).2]
      _ = _ := by simp [mul_comm]
  rw [hsum] at hc
  change S.card≤(I.card-1)/2
  omega

theorem triple_bad_residue (k : ℕ) (h : k%6=4 ∨ k%6=5) :
    (k*((k-1)/2))%3=1 := by
  rw [Nat.mul_mod]
  rcases h with h|h
  · have h1 : k%3=1 := by omega
    have h2 : ((k-1)/2)%3=1 := by omega
    rw [h1,h2]
  · have h1 : k%3=2 := by omega
    have h2 : ((k-1)/2)%3=2 := by omega
    rw [h1,h2]

theorem linearTriple_min_degree_cap {α : Type*} [DecidableEq α]
    (I : Finset α) (T : Finset (Finset α)) (hI : I.Nonempty)
    (ht : ∀ K∈T,K⊆I ∧ K.card=3)
    (hd : (↑T : Set (Finset α)).PairwiseDisjoint (fun K=>K.powersetCard 2)) :
    ∃ s∈I,(T.filter (fun K=>s∈K)).card≤tripleDegreeCap I.card := by
  classical
  let k := I.card
  let q := (k-1)/2
  have hb (s : α) (hs : s∈I) : (T.filter (fun K=>s∈K)).card≤q :=
    linearTriple_degree_bound I T ht hd s hs
  by_cases hr : k%6=4 ∨ k%6=5
  · by_contra hn
    push Not at hn
    have he (s : α) (hs : s∈I) : (T.filter (fun K=>s∈K)).card=q := by
      have h := hn s hs
      have h' := hb s hs
      change tripleDegreeCap k < _ at h
      rw [tripleDegreeCap,ite_eq_left hr] at h
      change q-1 < _ at h
      omega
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
    have hsum' : (∑ s∈I,(T.filter (fun K=>s∈K)).card)=k*q := by
      calc
        _ = ∑ _s∈I,q := Finset.sum_congr rfl (fun s hs=>he s hs)
        _ = _ := by simp [k]
    have hmul : k*q=3*T.card := hsum'.symm.trans hsum
    have hmod := triple_bad_residue k hr
    change (k*q)%3=1 at hmod
    rw [hmul] at hmod
    omega
  · obtain ⟨s,hs⟩ := hI
    refine ⟨s,hs,?_⟩
    change _≤tripleDegreeCap k
    rw [tripleDegreeCap,ite_eq_right hr]
    exact hb s hs

theorem crossNeighbor_degree_cap (t : ℤ) {A I : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hI : I⊆A) (hne : I.Nonempty)
    (hsafe : ∀ i∈(↑A : Set ℤ),Sidon (insert (t-i) (↑A : Set ℤ)))
    (hd : ∀ i∈(↑A : Set ℤ),t-i∉(↑A : Set ℤ)) :
    ∃ s∈I,(crossNeighbors t A I s).card≤tripleDegreeCap I.card := by
  classical
  obtain ⟨s,hs,hdeg⟩ := linearTriple_min_degree_cap I (repairTriples t A I) hne
    (fun K hK=>⟨(repairTriples_mem hK).1,(repairTriples_mem hK).2.1⟩)
    (repairTriples_linear t hA hI)
  refine ⟨s,hs,?_⟩
  have hsub : crossNeighbors t A I s ⊆
      ((repairTriples t A I).filter (fun K=>s∈K)).image (tripleLabel t) := by
    intro b hb
    obtain ⟨K,hK,hsK,he⟩ := crossNeighbor_triple t hI hsafe hd hs hb
    exact Finset.mem_image.mpr ⟨K,Finset.mem_filter.mpr ⟨hK,hsK⟩,he⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hdeg)


theorem repair_keep_one_cap (t : ℤ) {A I J : Finset ℤ}
    (hA : Sidon (↑A : Set ℤ)) (hI : I⊆A) (hJ : J⊆A)
    (hne : I.Nonempty)
    (hsafe : ∀ i∈(↑A : Set ℤ),Sidon (insert (t-i) (↑A : Set ℤ)))
    (hd : ∀ i∈(↑A : Set ℤ),t-i∉(↑A : Set ℤ))
    (hrep : Sidon (repaired t (↑I : Set ℤ) (↑J : Set ℤ))) :
    ∃ J' : Finset ℤ,J'⊆A ∧ J.card≤J'.card+(tripleDegreeCap I.card-1) ∧ (I∩J').Nonempty ∧
      Sidon (repaired t (↑I : Set ℤ) (↑J' : Set ℤ)) := by
  classical
  by_cases h : (I∩J).Nonempty
  · exact ⟨J,hJ,by omega,h,hrep⟩
  obtain ⟨s,hs,hN⟩ := crossNeighbor_degree_cap t hA hI hne hsafe hd
  let N := crossNeighbors t A I s
  let J' := insert s (J\N)
  have hsJ : s∉J := fun hj=>h ⟨s,Finset.mem_inter.mpr ⟨hs,hj⟩⟩
  have hJ' : J'⊆A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hI hs
    · exact hJ (Finset.mem_sdiff.mp hx).1
  have hc : J.card≤J'.card+(tripleDegreeCap I.card-1) := by
    have hsN := Finset.card_sdiff_add_card_inter J N
    have hi : (J∩N).card≤N.card := Finset.card_le_card (Finset.inter_subset_right)
    have hsi : s∉J\N := fun he=>hsJ (Finset.mem_sdiff.mp he).1
    change J.card≤(insert s (J\N)).card+(tripleDegreeCap I.card-1)
    rw [Finset.card_insert_of_notMem hsi]
    change N.card≤tripleDegreeCap I.card at hN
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

#print axioms ReflectedRepair.linearTriple_degree_bound
#print axioms ReflectedRepair.triple_bad_residue
#print axioms ReflectedRepair.linearTriple_min_degree_cap
#print axioms ReflectedRepair.crossNeighbor_degree_cap
#print axioms ReflectedRepair.repair_keep_one_cap
