/-
#44 finite prefix extension: deletion budget and separated translation.
Free variant, not the exact open FC main theorem. No mathematical novelty
claim. FC source 44.lean blob 0d70210e1d78b782b33a4c64514f148e9981e89f.
Literature context: https://www.erdosproblems.com/44
and Alexeev–Mixon, https://arxiv.org/abs/2510.19804 (perfect difference
set obstruction is stronger than the original extension problem).

Pyramid: certified #44 empty_start (PR #41) and #30 Singer.
Bridge: delete at most one vertex for each positive prefix difference;
translate the remaining large Sidon block so pure and mixed sums separate.
Clone: actual finite witness with a cardinality budget for arbitrary prefix.
The lost factor in interval length is 2; this does NOT yield density 1.
-/
import Erdos44EmptyStart

open Filter

namespace Erdos44.Prefix

def Avoids (B : Finset ℕ) (d : ℕ) : Prop :=
  ∀ b ∈ B, ∀ c ∈ B, b+d ≠ c

def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A.product A).filter fun p => p.1 < p.2).image fun p => p.2-p.1

theorem posDiffs_mem {A : Finset ℕ} {d : ℕ} :
    d ∈ posDiffs A ↔ ∃ a ∈ A, ∃ b ∈ A, a < b ∧ b-a = d := by
  simp only [posDiffs, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨a,b⟩,⟨hp,hab⟩,he⟩
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hp
    exact ⟨a,ha,b,hb,hab,he⟩
  · rintro ⟨a,ha,b,hb,hab,he⟩
    exact ⟨(a,b),⟨Finset.mem_product.mpr ⟨ha,hb⟩,hab⟩,he⟩

theorem posDiffs_positive {A : Finset ℕ} {d : ℕ} (hd : d ∈ posDiffs A) :
    0 < d := by
  obtain ⟨a,_,b,_,hab,he⟩ := posDiffs_mem.mp hd
  omega

theorem posDiffs_card_le (A : Finset ℕ) : (posDiffs A).card ≤ A.card.choose 2 := by
  unfold posDiffs
  exact Finset.card_image_le.trans_eq (Finset.card_product_filter_lt (s := A))

theorem avoids_subset {B C : Finset ℕ} {d : ℕ} (hCB : C ⊆ B) (h : Avoids B d) :
    Avoids C d := fun b hb c hc => h b (hCB hb) c (hCB hc)

/-- Positive differences in a Sidon set have a unique ordered owner. -/
theorem unique_owner {B : Finset ℕ} (hs : IsSidon (B : Set ℕ)) {d b c u v : ℕ}
    (hd : 0 < d) (hb : b ∈ B) (hc : c ∈ B) (hu : u ∈ B) (hv : v ∈ B)
    (hbc : b+d=c) (huv : u+d=v) : b=u ∧ c=v := by
  rcases hs b hb c hc v hv u hu (by omega) with h | h
  · omega
  · exact ⟨h.1,h.2.symm⟩

/-- Killing one difference costs at most one mark, even when the
difference was absent to begin with. -/
theorem delete_one {B : Finset ℕ} (hs : IsSidon (B : Set ℕ)) {d : ℕ} (hd : 0 < d) :
    ∃ C ⊆ B, Avoids C d ∧ B.card ≤ C.card+1 := by
  classical
  by_cases h : Avoids B d
  · exact ⟨B,Finset.Subset.rfl,h,by omega⟩
  · unfold Avoids at h
    push Not at h
    obtain ⟨b,hb,c,hc,hbc⟩ := h
    refine ⟨B.erase b,Finset.erase_subset _ _,?_,?_⟩
    · intro u hu v hv huv
      have he := unique_owner hs hd hb hc (Finset.mem_erase.mp hu).2
        (Finset.mem_erase.mp hv).2 hbc huv
      exact (Finset.mem_erase.mp hu).1 he.1.symm
    · rw [Finset.card_erase_of_mem hb]
      have hp : 0 < B.card := Finset.card_pos.mpr ⟨b,hb⟩
      omega

/-- Simultaneous finite cleaning; prior deletions cannot reintroduce a
difference. The charge is the number of distinct forbidden differences. -/
theorem delete_forbidden (D B : Finset ℕ) (hD : ∀ d ∈ D, 0 < d)
    (hs : IsSidon (B : Set ℕ)) :
    ∃ C ⊆ B, (∀ d ∈ D, Avoids C d) ∧ B.card ≤ C.card+D.card := by
  classical
  induction D using Finset.induction_on generalizing B with
  | empty => exact ⟨B,Finset.Subset.rfl,by simp,by simp⟩
  | @insert d D hnot ih =>
    obtain ⟨C,hCB,hC,hn⟩ := ih B (fun e he => hD e (Finset.mem_insert_of_mem he)) hs
    have hCs : IsSidon (C : Set ℕ) := Set.IsSidon.subset hs (Finset.coe_subset.mpr hCB)
    obtain ⟨E,hEC,hEd,hcost⟩ := delete_one hCs (hD d (Finset.mem_insert_self _ _))
    refine ⟨E,hEC.trans hCB,?_,?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact hEd
      · exact avoids_subset hEC (hC e he)
    · rw [Finset.card_insert_of_notMem hnot]
      omega

/-- Mixed sums are unique when the positive differences of the two
blocks are disjoint. No separation or density assumption is used. -/
theorem mixed_unique {A B : Finset ℕ}
    (h : ∀ d ∈ posDiffs A, Avoids B d)
    {a a' b b' : ℕ} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (he : a+b=a'+b') : a=a' ∧ b=b' := by
  by_cases hlt : a < a'
  · have hd : a'-a ∈ posDiffs A := posDiffs_mem.mpr ⟨a,ha,a',ha',hlt,rfl⟩
    exact False.elim (h _ hd b' hb' b hb (by omega))
  · by_cases hgt : a' < a
    · have hd : a-a' ∈ posDiffs A := posDiffs_mem.mpr ⟨a',ha',a,ha,hgt,rfl⟩
      exact False.elim (h _ hd b hb b' hb' (by omega))
    · omega

def shift (s : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.map ⟨fun b => s+b, fun _ _ h => Nat.add_left_cancel h⟩

theorem shift_mem {s x : ℕ} {B : Finset ℕ} :
    x ∈ shift s B ↔ ∃ b ∈ B, s+b=x := by
  unfold shift
  exact Finset.mem_map

theorem shift_card (s : ℕ) (B : Finset ℕ) : (shift s B).card = B.card := by
  simp [shift]

theorem shift_sidon {B : Finset ℕ} (hs : IsSidon (B : Set ℕ)) (s : ℕ) :
    IsSidon (shift s B : Set ℕ) := by
  intro i hi j hj k hk l hl he
  obtain ⟨i',hi',rfl⟩ := shift_mem.mp hi
  obtain ⟨j',hj',rfl⟩ := shift_mem.mp hj
  obtain ⟨k',hk',rfl⟩ := shift_mem.mp hk
  obtain ⟨l',hl',rfl⟩ := shift_mem.mp hl
  rcases hs i' hi' j' hj' k' hk' l' hl' (by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem shift_avoids {B : Finset ℕ} {d : ℕ} (h : Avoids B d) (s : ℕ) :
    Avoids (shift s B) d := by
  intro b hb c hc he
  obtain ⟨b',hb',rfl⟩ := shift_mem.mp hb
  obtain ⟨c',hc',rfl⟩ := shift_mem.mp hc
  exact h b' hb' c' hc' (by omega)

/-- Once the three sum bands are disjoint, the only new requirement is
mixed-sum uniqueness. The inequalities are checked explicitly. -/
theorem separated_union {A B : Finset ℕ} {N s L : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hB : IsSidon (B : Set ℕ))
    (hlo : ∀ a ∈ A, a ≤ N)
    (hhi : ∀ b ∈ B, s+1 ≤ b ∧ b ≤ s+L)
    (hgap : 2*N < s+1) (hgap' : N+(s+L) < 2*(s+1))
    (havoid : ∀ d ∈ posDiffs A, Avoids B d) :
    IsSidon (↑(A ∪ B) : Set ℕ) := by
  intro i hi j hj k hk l hl he
  change i ∈ A ∪ B at hi
  change j ∈ A ∪ B at hj
  change k ∈ A ∪ B at hk
  change l ∈ A ∪ B at hl
  rcases Finset.mem_union.mp hi with hi | hi <;>
    rcases Finset.mem_union.mp hj with hj | hj <;>
    rcases Finset.mem_union.mp hk with hk | hk <;>
    rcases Finset.mem_union.mp hl with hl | hl
  all_goals first
    | exact hA i hi j hj k hk l hl he
    | exact hB i hi j hj k hk l hl he
    | exact Or.inl (mixed_unique havoid hi hj hk hl he)
    | exact Or.inr (mixed_unique havoid hi hl hk hj (by omega))
    | obtain ⟨h1,h2⟩ := mixed_unique havoid hk hj hi hl (by omega)
      exact Or.inr ⟨h2,h1⟩
    | obtain ⟨h1,h2⟩ := mixed_unique havoid hk hl hi hj (by omega)
      exact Or.inl ⟨h2,h1⟩
    | (first | have h_i := hlo i hi | have h_i := hhi i hi)
      (first | have h_j := hlo j hj | have h_j := hhi j hj)
      (first | have h_k := hlo k hk | have h_k := hhi k hk)
      (first | have h_l := hlo l hl | have h_l := hhi l hl)
      omega

/-- Under the disjoint sum-band inequalities, disjoint positive
differences are also NECESSARY. This is the precise translation-only wall. -/
theorem separated_union_iff {A B : Finset ℕ} {N s L : ℕ}
    (hA : IsSidon (A : Set ℕ)) (hB : IsSidon (B : Set ℕ))
    (hlo : ∀ a ∈ A, a ≤ N)
    (hhi : ∀ b ∈ B, s+1 ≤ b ∧ b ≤ s+L)
    (hgap : 2*N < s+1) (hgap' : N+(s+L) < 2*(s+1)) :
    IsSidon (↑(A ∪ B) : Set ℕ) ↔ ∀ d ∈ posDiffs A, Avoids B d := by
  constructor
  · intro hs d hd b hb c hc hbc
    obtain ⟨a,ha,a',ha',hlt,he⟩ := posDiffs_mem.mp hd
    have haU : a ∈ (A ∪ B) := Finset.mem_union.mpr (Or.inl ha)
    have ha'U : a' ∈ (A ∪ B) := Finset.mem_union.mpr (Or.inl ha')
    have hbU : b ∈ (A ∪ B) := Finset.mem_union.mpr (Or.inr hb)
    have hcU : c ∈ (A ∪ B) := Finset.mem_union.mpr (Or.inr hc)
    rcases hs a haU a' ha'U c hcU b hbU (by omega) with h | h
    · omega
    · have hl := hlo a ha
      have hh := hhi b hb
      omega
  · exact separated_union hA hB hlo hhi hgap hgap'

/-- Finite prefix extension with an explicit loss budget and interval.
The suffix is a shifted subset of the supplied Sidon block. -/
theorem extend_with_budget (A B : Finset ℕ) (N L : ℕ)
    (ha : A ⊆ Finset.Icc 1 N) (hb : B ⊆ Finset.Icc 1 L)
    (hAs : IsSidon (A : Set ℕ)) (hBs : IsSidon (B : Set ℕ)) :
    ∃ T ⊆ Finset.Icc (N+1) (2*L+2*N),
      IsSidon (↑(A ∪ T) : Set ℕ) ∧
      A.card+B.card ≤ (A ∪ T).card+(posDiffs A).card := by
  obtain ⟨C,hCB,hC,hcost⟩ := delete_forbidden (posDiffs A) B
    (fun _ hd => posDiffs_positive hd) hBs
  let s := L+2*N
  let T := shift s C
  have hCs : IsSidon (C : Set ℕ) := Set.IsSidon.subset hBs (Finset.coe_subset.mpr hCB)
  have hlo : ∀ a ∈ A, a ≤ N := fun a h => (Finset.mem_Icc.mp (ha h)).2
  have hhi : ∀ b ∈ T, s+1 ≤ b ∧ b ≤ s+L := by
    intro b h
    obtain ⟨c,hc,rfl⟩ := shift_mem.mp h
    have hh := Finset.mem_Icc.mp (hb (hCB hc))
    omega
  have hTsub : T ⊆ Finset.Icc (N+1) (2*L+2*N) := by
    intro b h
    have hh := hhi b h
    dsimp [s] at hh
    exact Finset.mem_Icc.mpr (by omega)
  have hdis : Disjoint A T := by
    refine Finset.disjoint_left.mpr ?_
    intro b h1 h2
    have h3 := hlo b h1
    have h4 := hhi b h2
    dsimp [s] at h4
    omega
  refine ⟨T,hTsub,?_,?_⟩
  · apply separated_union hAs (shift_sidon hCs s) hlo hhi
    · dsimp [s]; omega
    · dsimp [s]; omega
    · exact fun d hd => shift_avoids (hC d hd) s
  · rw [Finset.card_union_of_disjoint hdis]
    change A.card+B.card ≤ A.card+(shift s C).card+(posDiffs A).card
    rw [shift_card]
    omega

/-- Plug in the certified maximizer, rather than an unproved dense
construction. This is valid at every finite L, including zero. -/
theorem extend_max (A : Finset ℕ) (N L : ℕ)
    (ha : A ⊆ Finset.Icc 1 N) (hAs : IsSidon (A : Set ℕ)) :
    ∃ T ⊆ Finset.Icc (N+1) (2*L+2*N),
      IsSidon (↑(A ∪ T) : Set ℕ) ∧
      A.card+Erdos30.h L ≤ (A ∪ T).card+(posDiffs A).card := by
  obtain ⟨B,hB,hBs,hcard⟩ := Erdos44.max_attained L
  rw [← hcard]
  exact extend_with_budget A B N L ha hB hAs hBs

/-! Tests: an unavoidable mixed collision survives arbitrary translation;
a single mark deletion fixes it. -/
theorem positive_test : IsSidon (↑({1,2,10,12} : Finset ℕ) : Set ℕ) := by decide

theorem falsifier_test : ¬ IsSidon (↑({1,2,9,10,12} : Finset ℕ) : Set ℕ) := by decide

theorem boundary_test : posDiffs (∅ : Finset ℕ) = ∅ := by decide

theorem perturbation_test :
    ¬ Avoids ({1,2,4} : Finset ℕ) 1 ∧ Avoids ({2,4} : Finset ℕ) 1 := by
  constructor
  · intro h
    exact h 1 (by decide) 2 (by decide) rfl
  · intro b hb c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

end Erdos44.Prefix

#print axioms Erdos44.Prefix.posDiffs_mem
#print axioms Erdos44.Prefix.posDiffs_positive
#print axioms Erdos44.Prefix.posDiffs_card_le
#print axioms Erdos44.Prefix.avoids_subset
#print axioms Erdos44.Prefix.unique_owner
#print axioms Erdos44.Prefix.delete_one
#print axioms Erdos44.Prefix.delete_forbidden
#print axioms Erdos44.Prefix.mixed_unique
#print axioms Erdos44.Prefix.shift_mem
#print axioms Erdos44.Prefix.shift_card
#print axioms Erdos44.Prefix.shift_sidon
#print axioms Erdos44.Prefix.shift_avoids
#print axioms Erdos44.Prefix.separated_union
#print axioms Erdos44.Prefix.separated_union_iff
#print axioms Erdos44.Prefix.extend_with_budget
#print axioms Erdos44.Prefix.extend_max
#print axioms Erdos44.Prefix.positive_test
#print axioms Erdos44.Prefix.falsifier_test
#print axioms Erdos44.Prefix.boundary_test
#print axioms Erdos44.Prefix.perturbation_test
