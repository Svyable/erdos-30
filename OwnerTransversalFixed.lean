/-
  Erdős #30 overnight front 3 — owner-transversal finite core (internal).

  Extends the wrap-ownership dichotomy (PR #17, do not merge there):
  present wrap values are owned by unique short pairs; owners of
  distinct present values have distinct sums (transversal); and every
  present value is owned internally to an end cluster, or by a pair
  touching the bulk — cross-cluster owners are excluded by separation.
  Hence present ≤ internal capacity + bulk-touching short differences.
  This is ONLY the finite counting core: it does not prove a uniform
  ε, ML/OWN, or any coefficient bound.  Finite present-horn examples
  (exact search, REPORT) show the bulk term cannot be removed without
  a profile / bulk-V hypothesis.
-/

import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option warningAsError true

namespace OwnerTransversalFixed

/-- Nonzero ordered differences have unique owners. Zero differences are excluded. -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → a - b = c - d → a = c ∧ b = d

/-- The usual unordered-sum Sidon property, including repeated summands. -/
def IsSidonSum (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Certified definition bridge: the repaired predicate is exactly sum-Sidon. -/
theorem isSidonDiff_iff_sum (A : Finset ℤ) :
    IsSidonDiff A ↔ IsSidonSum A := by
  constructor
  · intro h a ha b hb c hc d hd he
    by_cases hac : a = c
    · exact Or.inl ⟨hac, by omega⟩
    · have h' := h a ha c hc d hd b hb hac (by omega)
      exact Or.inr ⟨h'.1, h'.2.symm⟩
  · intro h a ha b hb c hc d hd hab he
    rcases h a ha d hd c hc b hb (by omega) with h' | h'
    · exact ⟨h'.1, h'.2.symm⟩
    · exact (hab h'.1).elim

/-- Wrap values of two end clusters at scale `N`. -/
def wrapSet (L R : Finset ℤ) (N : ℤ) : Finset ℤ :=
  (L ×ˢ R).image fun p => p.1 + N - p.2

/-- Positive differences realised inside `S`. -/
def posDiffs (S : Finset ℤ) : Finset ℤ :=
  ((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1

/-- Positive differences of pairs in `A` touching the bulk `A \ (L ∪ R)`. -/
def bulkTouchDiffs (A L R : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).filter fun p => p.1 < p.2 ∧ (p.1 ∉ L ∪ R ∨ p.2 ∉ L ∪ R)).image
    fun p => p.2 - p.1

theorem mem_posDiffs {S : Finset ℤ} {u : ℤ} :
    u ∈ posDiffs S ↔ ∃ x ∈ S, ∃ y ∈ S, x < y ∧ y - x = u := by
  constructor
  · intro hu
    rw [posDiffs, Finset.mem_image] at hu
    obtain ⟨p, hp, hpu⟩ := hu
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨p.1, hp.1.1, p.2, hp.1.2, hp.2, hpu⟩
  · rintro ⟨x, hx, y, hy, hlt, rfl⟩
    rw [posDiffs, Finset.mem_image]
    exact ⟨(x, y), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hlt⟩, rfl⟩

/-- Owner uniqueness: a positive difference has at most one owner pair. -/
theorem owner_unique {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (h : y - x = y' - x') (hpos : 0 < y - x) :
    x = x' ∧ y = y' := by
  obtain ⟨h1, h2⟩ := hA y hy x hx y' hy' x' hx' (by omega) h
  exact ⟨h2, h1⟩

/-- Transversal: owners of distinct positive differences have distinct
sums.  The map present value ↦ owner sum is injective. -/
theorem owner_sum_ne_of_diff_ne {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (hpos : 0 < y - x) (hpos' : 0 < y' - x')
    (hdiff : y - x ≠ y' - x') :
    x + y ≠ x' + y' := by
  intro hsum
  have h : x - y' = x' - y := by omega
  have hne : x ≠ y' := by omega
  obtain ⟨h1, h2⟩ := hA x hx y' hy' x' hx' y hy hne h
  exact hdiff (by omega)

/-- Internal difference sets of disjoint clusters in a Sidon set are
disjoint (positive differences are uniquely owned). -/
theorem posDiffs_disjoint {A L R : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hdisj : Disjoint L R) :
    Disjoint (posDiffs L) (posDiffs R) := by
  rw [Finset.disjoint_left]
  intro u huL huR
  rw [mem_posDiffs] at huL huR
  obtain ⟨x, hxL, y, hyL, hlt, hu⟩ := huL
  obtain ⟨x', hxR, y', hyR, hlt', hu'⟩ := huR
  have h := owner_unique hA (hL hxL) (hL hyL) (hR hxR) (hR hyR)
    (by omega : y - x = y' - x') (by omega)
  -- x = x' ∈ L ∩ R contradicts disjointness
  have hmem : x ∈ L ∩ R := Finset.mem_inter.mpr ⟨hxL, h.1 ▸ hxR⟩
  rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
  rw [hdisj] at hmem
  exact Finset.notMem_empty x hmem

/-- Internal capacity: `|Δ⁺(S)| ≤ |S|²` (image of the pair set). -/
theorem card_posDiffs_le {S : Finset ℤ} :
    (posDiffs S).card ≤ S.card * S.card := by
  unfold posDiffs
  calc (((S ×ˢ S).filter fun p => p.1 < p.2).image fun p => p.2 - p.1).card
      ≤ ((S ×ˢ S).filter fun p => p.1 < p.2).card := Finset.card_image_le
    _ ≤ (S ×ˢ S).card := Finset.card_filter_le _ _
    _ = S.card * S.card := Finset.card_product S S

/-- Symmetric internal capacity: `2·|Δ⁺(S)| ≤ |S|²`, since positive and
negative differences are disjoint subsets of all `|S|²` pair differences
with equal cardinality.  At profile scale this matches `|W_τ|` to
leading order, so internal owners alone cannot absorb the present horn
with any margin. -/
theorem two_mul_card_posDiffs_le {S : Finset ℤ} :
    2 * (posDiffs S).card ≤ S.card * S.card := by
  set P := posDiffs S with hP
  set Q := P.image (fun u => -u) with hQ
  have hQcard : Q.card = P.card :=
    Finset.card_image_of_injective P (fun a b h => by omega)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro u hu huQ
    rw [mem_posDiffs] at hu
    obtain ⟨x, -, y, -, hlt, hu_eq⟩ := hu
    rw [hQ, Finset.mem_image] at huQ
    obtain ⟨v, hv, hvu⟩ := huQ
    rw [mem_posDiffs] at hv
    obtain ⟨x', -, y', -, hlt', hv_eq⟩ := hv
    omega
  have hsub : P ∪ Q ⊆ (S ×ˢ S).image (fun p => p.2 - p.1) := by
    intro u hu
    rw [Finset.mem_union] at hu
    rcases hu with hu | hu
    · rw [mem_posDiffs] at hu
      obtain ⟨x, hx, y, hy, -, hu_eq⟩ := hu
      exact Finset.mem_image.mpr
        ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, hu_eq⟩
    · rw [hQ, Finset.mem_image] at hu
      obtain ⟨v, hv, hvu⟩ := hu
      rw [mem_posDiffs] at hv
      obtain ⟨x, hx, y, hy, -, hv_eq⟩ := hv
      exact Finset.mem_image.mpr
        ⟨(y, x), Finset.mem_product.mpr ⟨hy, hx⟩, by omega⟩
  have h1 : (P ∪ Q).card = P.card + Q.card :=
    Finset.card_union_of_disjoint hdisj
  have h2 : (P ∪ Q).card ≤ ((S ×ˢ S).image (fun p => p.2 - p.1)).card :=
    Finset.card_le_card hsub
  have h3 : ((S ×ˢ S).image (fun p => p.2 - p.1)).card ≤ S.card * S.card := by
    calc ((S ×ˢ S).image (fun p => p.2 - p.1)).card
        ≤ (S ×ˢ S).card := Finset.card_image_le
      _ = S.card * S.card := Finset.card_product S S
  omega

/-- Owner-transversal counting core.  Under separation
(`B < r - l` for `l ∈ L, r ∈ R`) and wrap bound (`u ≤ B` on `W`),
every present wrap value is owned inside `L`, inside `R`, or by a
bulk-touching pair.  Cross-cluster owners cannot own a wrap value. -/
theorem present_subset {A L R : Finset ℤ} {N B : ℤ}
    (_hL : L ⊆ A) (_hR : R ⊆ A)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r - l)
    (hW : ∀ u ∈ wrapSet L R N, u ≤ B) :
    (wrapSet L R N) ∩ posDiffs A ⊆
      posDiffs L ∪ posDiffs R ∪ bulkTouchDiffs A L R := by
  intro u hu
  rw [Finset.mem_inter] at hu
  obtain ⟨huW, huΔ⟩ := hu
  rw [mem_posDiffs] at huΔ
  obtain ⟨x, hxA, y, hyA, hlt, hu_eq⟩ := huΔ
  by_cases hxbulk : x ∈ L ∪ R
  · by_cases hybulk : y ∈ L ∪ R
    · -- both endpoints in clusters: classify
      rw [Finset.mem_union] at hxbulk hybulk
      rcases hxbulk with hxL | hxR <;> rcases hybulk with hyL | hyR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_posDiffs.mpr ⟨x, hxL, y, hyL, hlt, hu_eq⟩))
      · -- cross L→R: separation contradicts u ≤ B
        exfalso
        have h1 := hsep x hxL y hyR
        have h2 := hW u huW
        omega
      · -- cross R→L: separation gives y < x, contra x < y
        exfalso
        have h1 := hsep y hyL x hxR
        have h2 := hW u huW
        omega
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_posDiffs.mpr ⟨x, hxR, y, hyR, hlt, hu_eq⟩))
    · -- y in bulk
      refine Finset.mem_union_right _ ?_
      simp only [bulkTouchDiffs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨(x, y), ⟨⟨hxA, hyA⟩, hlt, Or.inr hybulk⟩, hu_eq⟩
  · -- x in bulk
    refine Finset.mem_union_right _ ?_
    simp only [bulkTouchDiffs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product]
    exact ⟨(x, y), ⟨⟨hxA, hyA⟩, hlt, Or.inl hxbulk⟩, hu_eq⟩

/-- Present count ≤ internal capacity + bulk-touching differences. -/
theorem present_le_internal_add_bulk {A L R : Finset ℤ} {N B : ℤ}
    (hL : L ⊆ A) (hR : R ⊆ A)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r - l)
    (hW : ∀ u ∈ wrapSet L R N, u ≤ B) :
    ((wrapSet L R N) ∩ posDiffs A).card ≤
      (posDiffs L).card + (posDiffs R).card + (bulkTouchDiffs A L R).card := by
  calc ((wrapSet L R N) ∩ posDiffs A).card
      ≤ (posDiffs L ∪ posDiffs R ∪ bulkTouchDiffs A L R).card :=
        Finset.card_le_card (present_subset hL hR hsep hW)
    _ ≤ (posDiffs L ∪ posDiffs R).card + (bulkTouchDiffs A L R).card :=
        Finset.card_union_le _ _
    _ ≤ ((posDiffs L).card + (posDiffs R).card) + (bulkTouchDiffs A L R).card := by
        have := Finset.card_union_le (posDiffs L) (posDiffs R)
        omega

/-- Bulk deficit form: bulk-touching short differences must cover any
present excess over internal capacity `|L|² + |R|²`.  Pricing this bulk
term (bulk-V excess) or bounding present away from `|L|·|R|` (missing
horn) is exactly the remaining owner-transversal gate — not proved here. -/
theorem bulk_ge_present_sub_internal {A L R : Finset ℤ} {N B : ℤ}
    (hL : L ⊆ A) (hR : R ⊆ A)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r - l)
    (hW : ∀ u ∈ wrapSet L R N, u ≤ B) :
    2 * ((wrapSet L R N) ∩ posDiffs A).card -
        (L.card * L.card + R.card * R.card) ≤
      2 * (bulkTouchDiffs A L R).card := by
  have h1 := present_le_internal_add_bulk hL hR hsep hW
  have h2 := two_mul_card_posDiffs_le (S := L)
  have h3 := two_mul_card_posDiffs_le (S := R)
  omega

/-- The parent predicate, reproduced verbatim for the falsifier. -/
def OldSidon (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem old_forces_equal {A : Finset ℤ} (h : OldSidon A)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) : x = y := by
  rcases h x hx x hx y hy y hy (by omega) with h' | h'
  · exact h'.1
  · exact h'.1

theorem two_point_valid : IsSidonDiff ({0,1} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab he
  simp at ha hb hc hd
  omega

theorem old_not_two : ¬ OldSidon ({0,1} : Finset ℤ) := by
  intro h
  have he := old_forces_equal h (x := 0) (y := 1) (by decide) (by decide)
  omega

/-- Every ordered positive owner occupies a distinct slot on BOTH axes.
    This holds for actual Sidon sets, not the degenerate parent predicate. -/
theorem pair_window_card_le_joint {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {D S : Finset ℤ} (hA : IsSidonDiff A)
    (hp : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hd : ∀ p ∈ P, p.2 - p.1 ∈ D)
    (hs : ∀ p ∈ P, p.1 + p.2 ∈ S) :
    P.card ≤ D.card ∧ P.card ≤ S.card := by
  constructor
  · apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2 - p.1)
    · exact hd
    · intro p hP q hQ he
      have h := owner_unique hA (hp p hP).1 (hp p hP).2.1
        (hp q hQ).1 (hp q hQ).2.1 he (by have := (hp p hP).2.2; omega)
      exact Prod.ext h.1 h.2
  · apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.1 + p.2)
    · exact hs
    · intro p hP q hQ he
      have hdiff : p.2 - p.1 = q.2 - q.1 := by
        by_contra hn
        exact owner_sum_ne_of_diff_ne hA (hp p hP).1 (hp p hP).2.1
          (hp q hQ).1 (hp q hQ).2.1
          (by have := (hp p hP).2.2; omega)
          (by have := (hp q hQ).2.2; omega) hn he
      have h := owner_unique hA (hp p hP).1 (hp p hP).2.1
        (hp q hQ).1 (hp q hQ).2.1 hdiff (by have := (hp p hP).2.2; omega)
      exact Prod.ext h.1 h.2

theorem sum_diff_parity (x y : ℤ) : (x + y) % 2 = (y - x) % 2 := by omega

/-- Distinct short differences alone do not imply distinct sums. -/
theorem difference_only_falsifier :
    (3 : ℤ) - 0 ≠ 2 - 1 ∧ (0 : ℤ) + 3 = 1 + 2 := by decide

/-- Slots of one parity on either coordinate axis. -/
def parityClass (D : Finset ℤ) (r : ℤ) : Finset ℤ :=
  D.filter fun d => d % 2 = r

/-- The owner capacity after enforcing the integral sum/difference lattice. -/
def jointParityCapacity (D S : Finset ℤ) : ℕ :=
  min (parityClass D 0).card (parityClass S 0).card +
    min (parityClass D 1).card (parityClass S 1).card

/-- Unmatched parity slots, written with natural subtraction. -/
def parityMismatch (D S : Finset ℤ) : ℕ :=
  ((parityClass D 0).card - (parityClass S 0).card) +
    ((parityClass S 0).card - (parityClass D 0).card) +
    ((parityClass D 1).card - (parityClass S 1).card) +
    ((parityClass S 1).card - (parityClass D 1).card)

theorem card_split_parity {α : Type*} [DecidableEq α]
    (P : Finset α) (f : α → ℤ) :
    P.card = (P.filter fun p => f p % 2 = 0).card +
      (P.filter fun p => f p % 2 = 1).card := by
  have hu : (P.filter fun p => f p % 2 = 0) ∪
      (P.filter fun p => f p % 2 = 1) = P := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      have hr : f p % 2 = 0 ∨ f p % 2 = 1 := by omega
      rcases hr with h0 | h1
      · exact Or.inl ⟨hp, h0⟩
      · exact Or.inr ⟨hp, h1⟩
  have hd : Disjoint (P.filter fun p => f p % 2 = 0)
      (P.filter fun p => f p % 2 = 1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h0 := (Finset.mem_filter.mp hp).2
    have h1 := (Finset.mem_filter.mp hq).2
    omega
  calc
    P.card = ((P.filter fun p => f p % 2 = 0) ∪
        (P.filter fun p => f p % 2 = 1)).card := congrArg Finset.card hu.symm
    _ = _ := Finset.card_union_of_disjoint hd

/-- A joint bound can be strictly smaller than either total axis capacity. -/
theorem pair_window_card_le_parity_joint {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {D S : Finset ℤ} (hA : IsSidonDiff A)
    (hp : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hd : ∀ p ∈ P, p.2 - p.1 ∈ D)
    (hs : ∀ p ∈ P, p.1 + p.2 ∈ S) :
    P.card ≤ jointParityCapacity D S := by
  have hc (r : ℤ) :
      (P.filter fun p => (p.2 - p.1) % 2 = r).card ≤
        min (parityClass D r).card (parityClass S r).card := by
    have h := pair_window_card_le_joint
      (P := P.filter fun p => (p.2 - p.1) % 2 = r)
      (D := parityClass D r) (S := parityClass S r) hA
      (fun p hP => hp p (Finset.mem_filter.mp hP).1)
      (by
        intro p hP
        exact Finset.mem_filter.mpr
          ⟨hd p (Finset.mem_filter.mp hP).1, (Finset.mem_filter.mp hP).2⟩)
      (by
        intro p hP
        refine Finset.mem_filter.mpr
          ⟨hs p (Finset.mem_filter.mp hP).1, ?_⟩
        calc
          (p.1 + p.2) % 2 = (p.2 - p.1) % 2 := sum_diff_parity p.1 p.2
          _ = r := (Finset.mem_filter.mp hP).2)
    exact le_min h.1 h.2
  calc
    P.card = (P.filter fun p => (p.2 - p.1) % 2 = 0).card +
        (P.filter fun p => (p.2 - p.1) % 2 = 1).card :=
      card_split_parity P (fun p => p.2 - p.1)
    _ ≤ jointParityCapacity D S := Nat.add_le_add (hc 0) (hc 1)

/-- Exact conservation: twice the usable capacity plus mismatch is total supply. -/
theorem jointParityCapacity_balance (D S : Finset ℤ) :
    2 * jointParityCapacity D S + parityMismatch D S = D.card + S.card := by
  have hD := card_split_parity D (fun d => d)
  have hS := card_split_parity S (fun s => s)
  unfold jointParityCapacity parityMismatch parityClass
  omega

/-- A quantitative deficit transfer; a uniform lower bound for the mismatch
on the actual near-extremal owner family is still a separate obligation. -/
theorem pair_parity_defect {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {D S : Finset ℤ} (hA : IsSidonDiff A)
    (hp : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hd : ∀ p ∈ P, p.2 - p.1 ∈ D)
    (hs : ∀ p ∈ P, p.1 + p.2 ∈ S) :
    2 * P.card + parityMismatch D S ≤ D.card + S.card := by
  have hc := pair_window_card_le_parity_joint hA hp hd hs
  have hb := jointParityCapacity_balance D S
  omega

/-- Nontrivial positive control: all six positive differences are distinct. -/
theorem four_point_valid : IsSidonDiff ({0, 1, 4, 6} : Finset ℤ) := by
  intro a ha b hb c hc d hd hab he
  simp at ha hb hc hd
  omega

/-- One-point perturbation creates the repeated difference 1. -/
theorem perturbation_breaks_sidon : ¬ IsSidonDiff ({0, 1, 4, 5} : Finset ℤ) := by
  intro h
  have he := h 1 (by decide) 0 (by decide) 5 (by decide) 4 (by decide)
    (by decide) (by decide)
  omega

/-- Separate total capacities miss a complete parity obstruction. -/
theorem parity_capacity_strict_example :
    jointParityCapacity ({1, 3} : Finset ℤ) ({2, 4} : Finset ℤ) = 0 ∧
      min ({1, 3} : Finset ℤ).card ({2, 4} : Finset ℤ).card = 2 := by
  decide

/-- Balanced slots can saturate: parity alone never supplies a uniform loss. -/
theorem parity_capacity_saturation :
    jointParityCapacity ({1, 2} : Finset ℤ) ({1, 4} : Finset ℤ) = 2 := by
  decide

/-- Diagonal sums of the same actual Sidon set consume sum slots. -/
def diagonalSums (A : Finset ℤ) : Finset ℤ :=
  A.image fun a => 2 * a

theorem owner_sum_not_diagonal {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y) :
    x + y ∉ diagonalSums A := by
  intro hm
  rw [diagonalSums, Finset.mem_image] at hm
  obtain ⟨a, ha, he⟩ := hm
  have h := (isSidonDiff_iff_sum A).mp hA x hx y hy a ha a ha (by omega)
  rcases h with ⟨hxa, hya⟩ | ⟨hxa, hya⟩ <;> omega

/-- Stronger joint bound after reserving every diagonal sum of the same set. -/
theorem pair_window_card_le_parity_diagonal {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {D S : Finset ℤ} (hA : IsSidonDiff A)
    (hp : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hd : ∀ p ∈ P, p.2 - p.1 ∈ D)
    (hs : ∀ p ∈ P, p.1 + p.2 ∈ S) :
    P.card ≤ jointParityCapacity D (S \ diagonalSums A) := by
  apply pair_window_card_le_parity_joint hA hp hd
  intro p hP
  exact Finset.mem_sdiff.mpr
    ⟨hs p hP, owner_sum_not_diagonal hA (hp p hP).1 (hp p hP).2.1
      (hp p hP).2.2⟩

/-- Exact loss from actual diagonal slots plus the residual parity mismatch. -/
theorem pair_parity_diagonal_defect {A : Finset ℤ} {P : Finset (ℤ × ℤ)}
    {D S : Finset ℤ} (hA : IsSidonDiff A)
    (hp : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hd : ∀ p ∈ P, p.2 - p.1 ∈ D)
    (hs : ∀ p ∈ P, p.1 + p.2 ∈ S) :
    2 * P.card + parityMismatch D (S \ diagonalSums A) +
      (S ∩ diagonalSums A).card ≤ D.card + S.card := by
  have hbase := pair_parity_defect hA hp hd (S := S \ diagonalSums A)
    (by
      intro p hP
      exact Finset.mem_sdiff.mpr
        ⟨hs p hP, owner_sum_not_diagonal hA (hp p hP).1 (hp p hP).2.1
          (hp p hP).2.2⟩)
  have hu : (S \ diagonalSums A) ∪ (S ∩ diagonalSums A) = S := by
    ext z
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdis : Disjoint (S \ diagonalSums A) (S ∩ diagonalSums A) := by
    rw [Finset.disjoint_left]
    intro z hz ht
    exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp ht).2
  have hc := Finset.card_union_of_disjoint hdis
  rw [hu] at hc
  omega

/-- The diagonal reservation strictly improves the bound for a valid Sidon set.
All three increasing pairs of {0,1,3} attain the improved capacity. -/
theorem diagonal_capacity_strict_example :
    IsSidonDiff ({0, 1, 3} : Finset ℤ) ∧
    jointParityCapacity ({1, 2, 3, 4} : Finset ℤ)
      ({0, 1, 2, 3, 4, 6} : Finset ℤ) = 4 ∧
    jointParityCapacity ({1, 2, 3, 4} : Finset ℤ)
      (({0, 1, 2, 3, 4, 6} : Finset ℤ) \
        diagonalSums ({0, 1, 3} : Finset ℤ)) = 3 := by
  constructor
  · intro a ha b hb c hc d hd hab he
    simp at ha hb hc hd
    omega
  · constructor <;> decide

end OwnerTransversalFixed

#print axioms OwnerTransversalFixed.owner_unique
#print axioms OwnerTransversalFixed.owner_sum_ne_of_diff_ne
#print axioms OwnerTransversalFixed.posDiffs_disjoint
#print axioms OwnerTransversalFixed.present_le_internal_add_bulk
#print axioms OwnerTransversalFixed.bulk_ge_present_sub_internal

#print axioms OwnerTransversalFixed.old_forces_equal
#print axioms OwnerTransversalFixed.two_point_valid
#print axioms OwnerTransversalFixed.old_not_two
#print axioms OwnerTransversalFixed.pair_window_card_le_joint
#print axioms OwnerTransversalFixed.sum_diff_parity
#print axioms OwnerTransversalFixed.difference_only_falsifier

#print axioms OwnerTransversalFixed.isSidonDiff_iff_sum
#print axioms OwnerTransversalFixed.pair_window_card_le_parity_joint
#print axioms OwnerTransversalFixed.jointParityCapacity_balance
#print axioms OwnerTransversalFixed.pair_parity_defect
#print axioms OwnerTransversalFixed.four_point_valid
#print axioms OwnerTransversalFixed.perturbation_breaks_sidon
#print axioms OwnerTransversalFixed.parity_capacity_strict_example
#print axioms OwnerTransversalFixed.parity_capacity_saturation

#print axioms OwnerTransversalFixed.owner_sum_not_diagonal
#print axioms OwnerTransversalFixed.pair_window_card_le_parity_diagonal
#print axioms OwnerTransversalFixed.pair_parity_diagonal_defect
#print axioms OwnerTransversalFixed.diagonal_capacity_strict_example
