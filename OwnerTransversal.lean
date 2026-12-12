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

import Erdos30
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OwnerTransversal

/-- Historical predicate: includes zero differences and hence is too strong. -/
def LegacySidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Standard Sidon condition: only nonzero ordered differences must be unique. -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → a ≠ b → a = c ∧ b = d

def IsSidonSum (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem legacy_subsingleton {A : Finset ℤ} (h : LegacySidonDiff A)
    {a b : ℤ} (ha : a ∈ A) (hb : b ∈ A) : a = b := by
  rcases h a ha a ha b hb b hb (by omega) with h' | h' <;> exact h'.1

theorem sidon_diff_iff_sum (A : Finset ℤ) : IsSidonDiff A ↔ IsSidonSum A := by
  constructor
  · intro h a ha b hb c hc d hd he
    by_cases hac : a = c
    · exact Or.inl ⟨hac, by omega⟩
    · have h' := h a ha c hc d hd b hb (by omega) hac
      exact Or.inr ⟨h'.1, h'.2.symm⟩
  · intro h a ha b hb c hc d hd he hne
    rcases h a ha d hd c hc b hb (by omega) with h' | h'
    · exact ⟨h'.1, h'.2.symm⟩
    · exact False.elim (hne h'.1)

/-- The corrected predicate crosses to the repository's canonical
formal-conjectures sum API, with its original quantifier order. -/
theorem sidon_diff_iff_isSidon (A : Finset ℤ) :
    IsSidonDiff A ↔ _root_.IsSidon (A : Set ℤ) := by
  rw [sidon_diff_iff_sum]
  constructor
  · intro h a ha c hc b hb d hd he
    exact h a ha b hb c hc d hd he
  · intro h a ha b hb c hc d hd he
    exact h a ha c hc b hb d hd he

theorem two_point_control : IsSidonDiff ({0, 1} : Finset ℤ) ∧
    ¬ LegacySidonDiff ({0, 1} : Finset ℤ) := by
  constructor
  · intro a ha b hb c hc d hd he hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    omega
  · intro h
    have h' := legacy_subsingleton h (a := 0) (b := 1) (by simp) (by simp)
    omega

/-- Wrap values of two end clusters at scale `N`. -/
def wrapSet (L R : Finset ℤ) (N : ℤ) : Finset ℤ :=
  (L ×ˢ R).image fun p => p.1 + N - p.2


/-- Corrected wrap-cardinality bridge: the same Sidon hypothesis used by
the shadow theorems implies injectivity of the actual endpoint pairs. -/
theorem wrap_injOn {A L R : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    Set.InjOn (fun p : ℤ × ℤ => p.1 + N - p.2) ↑(L ×ˢ R) := by
  intro p hp q hq he
  change p.1 + N - p.2 = q.1 + N - q.2 at he
  simp only [Finset.mem_coe, Finset.mem_product] at hp hq
  have hne : p.1 ≠ p.2 := by
    intro h
    have hpR : p.1 ∈ R := by simpa only [h] using hp.2
    exact Finset.disjoint_left.mp hdisj hp.1 hpR
  have hh := hA p.1 (hL hp.1) p.2 (hR hp.2)
    q.1 (hL hq.1) q.2 (hR hq.2) (by omega) hne
  exact Prod.ext hh.1 hh.2

theorem card_wrapSet {A L R : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    (wrapSet L R N).card = L.card * R.card := by
  unfold wrapSet
  rw [Finset.card_image_of_injOn (wrap_injOn hA hL hR hdisj),
    Finset.card_product]

/-- Demand and its owners are now counted under the corrected hypothesis
on one and the same finite set A. -/
theorem wrap_dichotomy {A L R Δ : Finset ℤ} {N : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hdisj : Disjoint L R) :
    L.card * R.card =
      ((wrapSet L R N) ∩ Δ).card + ((wrapSet L R N) \ Δ).card := by
  rw [← card_wrapSet hA hL hR hdisj]
  exact (Finset.card_inter_add_card_sdiff _ _).symm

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
  have h' := hA y hy x hx y' hy' x' hx' h (by omega)
  exact ⟨h'.2, h'.1⟩

/-- Transversal: owners of distinct positive differences have distinct
sums.  The map present value ↦ owner sum is injective. -/
theorem owner_sum_ne_of_diff_ne {A : Finset ℤ} (hA : IsSidonDiff A)
    {x y x' y' : ℤ} (hx : x ∈ A) (hy : y ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A)
    (hpos : 0 < y - x) (hpos' : 0 < y' - x')
    (hdiff : y - x ≠ y' - x') :
    x + y ≠ x' + y' := by
  intro hsum
  rcases (sidon_diff_iff_sum A).mp hA x hx y hy x' hx' y' hy' hsum with h' | h' <;> omega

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

/-- A bulk-bulk owner of a wrap creates two distinct complementary
medium differences and a cross-sum separation of exactly N. -/
theorem complementary_shadow {A : Finset ℤ} (hA : IsSidonDiff A)
    {l x y r N : ℤ} (hl : l ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hr : r ∈ A)
    (hord : l < x ∧ x < y ∧ y < r)
    (hw : y - x = N + l - r) :
    y - x < y - l ∧ y - l < r - l ∧
    y - x < r - x ∧ r - x < r - l ∧
    y - l ≠ r - x ∧ (y - l) + (r - x) = N ∧ l + x + N = r + y := by
  refine ⟨by omega, by omega, by omega, by omega, ?_, by omega, by omega⟩
  intro he
  have hh := owner_unique hA hl hy hx hr he (by omega)
  omega

/-- Across one fixed left cut, no shadow value may be reused by a
different bulk-bulk configuration; opposite orientations cannot collide. -/
theorem shadow_collision_identifies {A : Finset ℤ} (hA : IsSidonDiff A)
    {l x y r l' x' y' r' N cut : ℤ}
    (hl : l ∈ A) (hx : x ∈ A) (hy : y ∈ A) (hr : r ∈ A)
    (hl' : l' ∈ A) (hx' : x' ∈ A) (hy' : y' ∈ A) (hr' : r' ∈ A)
    (hord : l ≤ cut ∧ cut < x ∧ x < y ∧ y < r)
    (hord' : l' ≤ cut ∧ cut < x' ∧ x' < y' ∧ y' < r')
    (hw : y - x = N + l - r) (hw' : y' - x' = N + l' - r')
    (he : y - l = y' - l' ∨ y - l = r' - x' ∨
      r - x = y' - l' ∨ r - x = r' - x') :
    l = l' ∧ x = x' ∧ y = y' ∧ r = r' := by
  have direct (he' : y - l = y' - l') : l = l' ∧ x = x' ∧ y = y' ∧ r = r' := by
    have h1 := owner_unique hA hl hy hl' hy' he' (by omega)
    have h2 := owner_unique hA hx hr hx' hr' (by omega : r - x = r' - x') (by omega)
    exact ⟨h1.1, h2.1, h1.2, h2.2⟩
  rcases he with he | he | he | he
  · exact direct he
  · have hh := owner_unique hA hl hy hx' hr' he (by omega)
    omega
  · have hh := owner_unique hA hx hr hl' hy' he (by omega)
    omega
  · exact direct (by omega)

/-- A nonempty four-point configuration exercising the shadow mechanism.
The nearby set {0,1,4,8} fails because 0+8=4+4. -/
theorem four_point_shadow_control :
    IsSidonDiff ({0, 1, 4, 10} : Finset ℤ) ∧
    4 - 1 = (13 : ℤ) + 0 - 10 ∧
    (4 - 0) + (10 - 1) = (13 : ℤ) ∧
    ¬ IsSidonDiff ({0, 1, 4, 8} : Finset ℤ) := by
  refine ⟨?_, by omega, by omega, ?_⟩
  · intro a ha b hb c hc d hd he hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    omega
  · intro h
    have hh := h 8 (by simp) 4 (by simp) 4 (by simp) 0 (by simp)
      (by omega) (by omega)
    omega


/-- A uniform obstruction to pricing an interior owner by its shadows
inside the same boxcar window.  The family has fixed cardinality four,
so this does not falsify the near-extremal profile hypothesis. -/
theorem interior_shadow_escape (H N : ℤ) (hH : 2 ≤ H) (hN : 3 * H + 3 ≤ N) :
    IsSidonDiff ({0, H, H + 1, N - 1} : Finset ℤ) ∧
    (0 < H ∧ H < H + 1 ∧ H + 1 < N - 1) ∧
    (H + 1) - H = N + 0 - (N - 1) ∧
    H < (H + 1) - 0 ∧ H < (N - 1) - H := by
  refine ⟨?_, ⟨by omega, by omega, by omega⟩, by omega, by omega, by omega⟩
  intro a ha b hb c hc d hd he hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  omega

/-- In the preceding family, both shadow weights are zero even though
the short owner's unnormalised boxcar weight is strictly positive. -/
theorem shadow_escape_zero_weight (H N : ℤ)
    (hH : 2 ≤ H) (hN : 3 * H + 3 ≤ N) :
    (H - ((H + 1) - 0)).toNat + (H - ((N - 1) - H)).toNat = 0 ∧
    0 < (H - ((H + 1) - H)).toNat := by
  omega

end OwnerTransversal

#print axioms OwnerTransversal.owner_unique
#print axioms OwnerTransversal.owner_sum_ne_of_diff_ne
#print axioms OwnerTransversal.posDiffs_disjoint
#print axioms OwnerTransversal.present_le_internal_add_bulk
#print axioms OwnerTransversal.bulk_ge_present_sub_internal

#print axioms OwnerTransversal.legacy_subsingleton
#print axioms OwnerTransversal.sidon_diff_iff_sum
#print axioms OwnerTransversal.two_point_control
#print axioms OwnerTransversal.complementary_shadow
#print axioms OwnerTransversal.shadow_collision_identifies

#print axioms OwnerTransversal.sidon_diff_iff_isSidon
#print axioms OwnerTransversal.four_point_shadow_control

#print axioms OwnerTransversal.card_wrapSet
#print axioms OwnerTransversal.wrap_dichotomy
#print axioms OwnerTransversal.interior_shadow_escape
#print axioms OwnerTransversal.shadow_escape_zero_weight
