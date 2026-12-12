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

import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OwnerTransversal

/-- Sidon in difference form (same as WrapOwnership). -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → a ≠ b → a = c ∧ b = d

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
  obtain ⟨h1,h2⟩ := hA y hy x hx y' hy' x' hx' h (by omega)
  exact ⟨h2,h1⟩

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
  obtain ⟨h1,h2⟩ := hA x hx y' hy' x' hx' y hy h hne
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

/-- Sharp internal capacity: `2·|Δ⁺(S)| ≤ |S|²`, since positive and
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

/-! Joint sum/difference budget. Both transversals use the SAME pair set.
The earlier zero-difference definition accidentally prohibited all
non-singletons; the guard is essential, not a stronger Sidon hypothesis. -/

/-- The unguarded legacy definition implies cardinality at most one. -/
theorem legacy_zero_difference_collapse {A : Finset ℤ}
    (h : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a-b=c-d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)) :
    A.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rcases h a ha a ha b hb b hb (by omega) with hh | hh <;> exact hh.1

/-- Nontrivial Sidon control: the corrected predicate is realizable. -/
theorem nonvacuous_sidon : IsSidonDiff ({0,1,3} : Finset ℤ) := by
  intro a ha b hb c hc d hd he hne
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb hc hd
  omega

/-- Off-diagonal sums cannot consume a diagonal slot: a midpoint
would create two distinct equal positive differences. -/
theorem sum_ne_diagonal {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y a : ℤ} (hx : x ∈ A) (hy : y ∈ A) (ha : a ∈ A) (hlt : x < y) :
    x+y ≠ a+a := by
  intro he
  obtain ⟨h₁,h₂⟩ := hA a ha x hx y hy a ha (by omega) (by omega)
  omega

/-- Same-pair sum and difference have exactly the same parity. -/
theorem owner_parity (x y : ℤ) : (y-x)%2=(x+y)%2 := by omega

/-- Simultaneous capacity of the actual owner pairs, split by parity.
S may be any sum band, or a band already stripped of sums of excluded
pairs. D may likewise be a prescribed difference band.
This is a finite constraint; no asymptotic gap is asserted. -/
theorem joint_parity_capacity {A : Finset ℤ} (hA : IsSidonDiff A)
    (P : Finset (ℤ × ℤ)) (D S : Finset ℤ)
    (hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hD : ∀ p ∈ P, p.2-p.1 ∈ D)
    (hS : ∀ p ∈ P, p.1+p.2 ∈ S) :
    P.card ≤
      min (D.filter (fun d => d%2=0)).card
          ((S \ A.image (fun a => a+a)).filter (fun s => s%2=0)).card +
      min (D.filter (fun d => d%2=1)).card
          ((S \ A.image (fun a => a+a)).filter (fun s => s%2=1)).card := by
  classical
  let Pe (k : ℤ) := P.filter (fun p => (p.2-p.1)%2=k)
  let De (k : ℤ) := D.filter (fun d => d%2=k)
  let Se (k : ℤ) := (S \ A.image (fun a => a+a)).filter (fun s => s%2=k)
  have hcap (k : ℤ) : (Pe k).card ≤ min (De k).card (Se k).card := by
    apply le_min
    · apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2-p.1)
      · intro p hp
        obtain ⟨hpP,hk⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨hD p hpP,hk⟩
      · intro p hp q hq he
        obtain ⟨hp₁,hp₂,hpl⟩ := hP p (Finset.mem_filter.mp hp).1
        obtain ⟨hq₁,hq₂,hql⟩ := hP q (Finset.mem_filter.mp hq).1
        obtain ⟨h₁,h₂⟩ := owner_unique hA hp₁ hp₂ hq₁ hq₂ he (by omega)
        exact Prod.ext h₁ h₂
    · apply Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.1+p.2)
      · intro p hp
        obtain ⟨hpP,hk⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp₁,hp₂,hpl⟩ := hP p hpP
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_sdiff.mpr ⟨hS p hpP,?_⟩,?_⟩
        · intro hd
          obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hd
          exact sum_ne_diagonal hA hp₁ hp₂ ha hpl he.symm
        · rw [← owner_parity]
          exact hk
      · intro p hp q hq he
        obtain ⟨hp₁,hp₂,hpl⟩ := hP p (Finset.mem_filter.mp hp).1
        obtain ⟨hq₁,hq₂,hql⟩ := hP q (Finset.mem_filter.mp hq).1
        by_cases hd : p.2-p.1=q.2-q.1
        · obtain ⟨h₁,h₂⟩ := owner_unique hA hp₁ hp₂ hq₁ hq₂ hd (by omega)
          exact Prod.ext h₁ h₂
        · exact False.elim (owner_sum_ne_of_diff_ne hA hp₁ hp₂ hq₁ hq₂
            (by omega) (by omega) hd he)
  have hcomp : Pe 1 = P.filter (fun p => ¬ (p.2-p.1)%2=0) := by
    ext p
    simp only [Pe,Finset.mem_filter]
    constructor
    · rintro ⟨hp,h⟩
      exact ⟨hp,by omega⟩
    · rintro ⟨hp,h⟩
      exact ⟨hp,by omega⟩
  have hpart : (Pe 0).card+(Pe 1).card=P.card := by
    rw [hcomp]
    exact Finset.card_filter_add_card_filter_not _
  have h0 := hcap 0
  have h1 := hcap 1
  change P.card ≤ min (De 0).card (Se 0).card + min (De 1).card (Se 1).card
  omega


/-- Semantic bridge to the usual unordered-sum definition of a Sidon set.
The zero-difference guard is exactly what makes diagonal pairs harmless. -/
theorem sidonDiff_iff_sum_unique (A : Finset ℤ) :
    IsSidonDiff A ↔
      ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
        a+b=c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  constructor
  · intro h a ha b hb c hc d hd he
    by_cases had : a=d
    · exact Or.inr ⟨had,by omega⟩
    · obtain ⟨hac,hdb⟩ := h a ha d hd c hc b hb (by omega) had
      exact Or.inl ⟨hac,hdb.symm⟩
  · intro h a ha b hb c hc d hd he hne
    rcases h a ha d hd c hc b hb (by omega) with hh | hh
    · exact ⟨hh.1,hh.2.symm⟩
    · exact False.elim (hne hh.1)

/-- A three-term progression is rejected by the corrected predicate. -/
theorem arithmetic_progression_falsifier :
    ¬ IsSidonDiff ({0,1,2} : Finset ℤ) := by
  intro h
  have hh := h 1 (by decide) 0 (by decide) 2 (by decide) 1 (by decide)
    (by decide) (by decide)
  omega

/-- Joint parity capacity can strictly improve both unstratified capacities. -/
theorem joint_parity_strict_control :
    let A : Finset ℤ := {0,1,3}
    let D : Finset ℤ := {1,2,4}
    let S : Finset ℤ := {1,3,5}
    min (D.filter (fun d => d%2=0)).card
        ((S \ A.image (fun a => a+a)).filter (fun s => s%2=0)).card +
      min (D.filter (fun d => d%2=1)).card
        ((S \ A.image (fun a => a+a)).filter (fun s => s%2=1)).card = 1 ∧
    min D.card S.card = 3 := by decide

/-- The same-pair bound is sharp on an actual nontrivial Sidon set.
A strict normalized gap needs an additional profile hypothesis. -/
theorem joint_parity_saturation_control :
    let A : Finset ℤ := {0,1,3}
    let P : Finset (ℤ × ℤ) := {(0,1),(0,3),(1,3)}
    let D : Finset ℤ := {1,2,3}
    let S : Finset ℤ := {0,1,2,3,4,6}
    P.card = 3 ∧
    min (D.filter (fun d => d%2=0)).card
        ((S \ A.image (fun a => a+a)).filter (fun s => s%2=0)).card +
      min (D.filter (fun d => d%2=1)).card
        ((S \ A.image (fun a => a+a)).filter (fun s => s%2=1)).card = P.card := by decide

#print axioms sidonDiff_iff_sum_unique
#print axioms arithmetic_progression_falsifier
#print axioms joint_parity_strict_control
#print axioms joint_parity_saturation_control

#print axioms legacy_zero_difference_collapse
#print axioms nonvacuous_sidon
#print axioms sum_ne_diagonal
#print axioms owner_parity
#print axioms joint_parity_capacity

end OwnerTransversal

#print axioms OwnerTransversal.owner_unique
#print axioms OwnerTransversal.owner_sum_ne_of_diff_ne
#print axioms OwnerTransversal.posDiffs_disjoint
#print axioms OwnerTransversal.present_le_internal_add_bulk
#print axioms OwnerTransversal.bulk_ge_present_sub_internal
