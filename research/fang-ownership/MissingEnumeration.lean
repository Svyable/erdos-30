import UniformCeilingGap
import Mathlib.Tactic
import Mathlib.Order.Interval.Finset.Fin

/-! Exact enumeration infrastructure for the first missing positive
differences. No analytic estimate or coefficient improvement is asserted. -/

namespace Erdos30.MissingEnumeration

open Finset
open scoped Classical

/-- The rank of the i-th element of a finite ordered set is i+1.
The enumeration is Mathlib's increasing order embedding. -/
theorem rank_orderEmb (s : Finset ℕ) (i : Fin s.card) :
    (s.filter (fun d => d ≤ s.orderEmbOfFin rfl i)).card = (i : ℕ) + 1 := by
  classical
  let e := s.orderEmbOfFin rfl
  have hEq : s.filter (fun d => d ≤ e i) = (Finset.Iic i).image e := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hd, hle⟩
      have hr : d ∈ Set.range e := by
        rw [show Set.range e = (s : Set ℕ) from Finset.range_orderEmbOfFin s rfl]
        exact hd
      obtain ⟨j, rfl⟩ := hr
      have hji : j ≤ i := by
        by_contra! hj
        exact (not_lt_of_ge hle) (e.strictMono hj)
      exact ⟨j,hji,rfl⟩
    · rintro ⟨j,hji,rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s rfl j, e.monotone hji⟩
  change (s.filter (fun d => d ≤ e i)).card = _
  rw [hEq, Finset.card_image_of_injective _ e.injective, Fin.card_Iic]

/-- Filter by one-based rank, exactly the image of the first k indices. -/
theorem rank_filter_eq (s : Finset ℕ) (k : ℕ) :
    (s.filter (fun d => (s.filter (fun x => x ≤ d)).card ≤ k)) =
      ((Finset.univ : Finset (Fin s.card)).filter (fun (i : Fin s.card) => i.val < k)).image
        (s.orderEmbOfFin rfl) := by
  classical
  let e := s.orderEmbOfFin rfl
  ext d
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hd,hr⟩
    have hm : d ∈ Set.range e := by
      rw [show Set.range e = (s : Set ℕ) from Finset.range_orderEmbOfFin s rfl]
      exact hd
    obtain ⟨i,rfl⟩ := hm
    have h := rank_orderEmb s i
    change (s.filter (fun x => x ≤ e i)).card = _ at h
    exact ⟨i,by omega,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    refine ⟨Finset.orderEmbOfFin_mem s rfl i,?_⟩
    rw [rank_orderEmb]
    omega

/-- Enough indices are available; this is a genuine initial segment
of length k, including the empty prefix. -/
theorem index_prefix_card (n k : ℕ) (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun (i : Fin n) => i.val < k)).card = k := by
  classical
  let f : Fin k → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Fin.ext
    exact congrArg (fun x : Fin n => x.val) h
  have heq : ((Finset.univ : Finset (Fin n)).filter (fun (i : Fin n) => i.val < k)) =
      (Finset.univ : Finset (Fin k)).image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
    · rintro ⟨j,rfl⟩
      exact j.isLt
  rw [heq, Finset.card_image_of_injective _ hf]
  simp

theorem rank_filter_card (s : Finset ℕ) (k : ℕ) (hk : k ≤ s.card) :
    (s.filter (fun d => (s.filter (fun x => x ≤ d)).card ≤ k)).card = k := by
  classical
  rw [rank_filter_eq, Finset.card_image_of_injective _ (s.orderEmbOfFin rfl).injective]
  exact index_prefix_card s.card k hk

/-- Reuse the exact missing predicate from the merged reduction. -/
abbrev missing := Erdos30.CeilingGap.missing

noncomputable def pool (N : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (N+A.card)).filter (missing A)

theorem missing_tail {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Finset.Icc 1 N) {d : ℕ} (hd : N ≤ d) : missing A d := by
  refine ⟨by omega,?_⟩
  rintro ⟨a,ha,b,hb,eq⟩
  have ha' := Finset.mem_Icc.mp (hA ha)
  have hb' := Finset.mem_Icc.mp (hA hb)
  omega

theorem pool_enough {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Finset.Icc 1 N) : A.card / 2 ≤ (pool N A).card := by
  classical
  have hsub : Finset.Icc N (N+A.card) ⊆ pool N A := by
    intro d hd
    have h := Finset.mem_Icc.mp hd
    unfold pool
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,h.2⟩,
      missing_tail hN hA h.1⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- For a member of the pool, its finite rank equals its global positive
missing rank. Thus the finite cutoff does not change the first indices. -/
theorem pool_rank {N : ℕ} {A : Finset ℕ} {d : ℕ} (hd : d ∈ pool N A) :
    ((pool N A).filter (fun x => x ≤ d)) =
      (Finset.Icc 1 d).filter (missing A) := by
  classical
  unfold pool at hd ⊢
  have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1,_⟩,hm⟩,hx⟩
    exact ⟨⟨h1,hx⟩,hm⟩
  · rintro ⟨⟨h1,hx⟩,hm⟩
    exact ⟨⟨⟨h1,hx.trans hb⟩,hm⟩,hx⟩

/-- The original rank predicate, written verbatim. -/
noncomputable def selected (N : ℕ) (A : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 (N+A.card)).filter (fun d =>
    missing A d ∧ ((Finset.Icc 1 d).filter (missing A)).card ≤ A.card/2)

theorem selected_eq (N : ℕ) (A : Finset ℕ) :
    selected N A = (pool N A).filter
      (fun d => ((pool N A).filter (fun x => x ≤ d)).card ≤ A.card/2) := by
  classical
  ext d
  constructor
  · intro hd
    unfold selected at hd
    have hh := Finset.mem_filter.mp hd
    have hp : d ∈ pool N A := by
      unfold pool
      exact Finset.mem_filter.mpr ⟨hh.1,hh.2.1⟩
    exact Finset.mem_filter.mpr ⟨hp,by rw [pool_rank hp]; exact hh.2.2⟩
  · intro hd
    have hh := Finset.mem_filter.mp hd
    have hmem : d ∈ pool N A := hh.1
    unfold pool at hmem
    have hp := Finset.mem_filter.mp hmem
    unfold selected
    exact Finset.mem_filter.mpr ⟨hp.1,⟨hp.2,by
      have h := hh.2
      rw [pool_rank hh.1] at h
      exact h⟩⟩

/-- The finite cutoff imposes no additional constraint: every globally
rank-eligible missing difference is already in the cutoff. -/
theorem selected_iff_global_rank {N : ℕ} {A : Finset ℕ}
    (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (d : ℕ) :
    d ∈ selected N A ↔ missing A d ∧
      ((Finset.Icc 1 d).filter (missing A)).card ≤ A.card/2 := by
  classical
  unfold selected
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · rintro ⟨hm,hr⟩
    have hd : d ≤ N + A.card := by
      by_contra! hlarge
      have hsub : Finset.Icc N (N+A.card) ⊆
          (Finset.Icc 1 d).filter (missing A) := by
        intro x hx
        have hh := Finset.mem_Icc.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
          missing_tail hN hA hh.1⟩
      have hcard := Finset.card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    exact ⟨Finset.mem_Icc.mpr ⟨hm.1,hd⟩,hm,hr⟩

theorem selected_card {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hA : A ⊆ Finset.Icc 1 N) : (selected N A).card = A.card/2 := by
  rw [selected_eq]
  exact rank_filter_card _ _ (pool_enough hN hA)

/-- Exact statement of first-half enumeration: selected values are the
image of precisely the first floor(card/2) indices of the ordered pool. -/
theorem selected_initial_segment (N : ℕ) (A : Finset ℕ) :
    selected N A =
      ((Finset.univ : Finset (Fin (pool N A).card)).filter
        (fun (i : Fin (pool N A).card) => i.val < A.card/2)).image ((pool N A).orderEmbOfFin rfl) := by
  rw [selected_eq, rank_filter_eq]

theorem selected_empty (N : ℕ) : selected N ∅ = ∅ := by
  classical
  rw [selected_initial_segment]
  simp

/-- The actual previously merged statistic is the sum over the exact
initial segment; no disconnected redefinition of that statistic. -/
theorem missingSquare_eq_initial_sum (N : ℕ) (A : Finset ℕ) :
    Erdos30.CeilingGap.missingSquare N A =
      ∑ i ∈ ((Finset.univ : Finset (Fin (pool N A).card)).filter
        (fun (i : Fin (pool N A).card) => i.val < A.card/2)),
        ((pool N A).orderEmbOfFin rfl i)^2 := by
  classical
  change (∑ d ∈ selected N A, d^2) = _
  rw [selected_initial_segment, Finset.sum_image]
  intro a _ b _ h
  exact ((pool N A).orderEmbOfFin rfl).injective h

theorem selected_singleton (N a : ℕ) : selected N {a} = ∅ := by
  classical
  rw [selected_initial_segment]
  simp

#print axioms rank_orderEmb
#print axioms rank_filter_eq
#print axioms index_prefix_card
#print axioms rank_filter_card
#print axioms missing_tail
#print axioms pool_enough
#print axioms pool_rank
#print axioms selected_eq
#print axioms selected_iff_global_rank
#print axioms selected_card
#print axioms selected_initial_segment
#print axioms selected_empty
#print axioms selected_singleton
#print axioms missingSquare_eq_initial_sum

end Erdos30.MissingEnumeration
