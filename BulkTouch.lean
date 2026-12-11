/-
  Erdős #30 bulk-touch attack — finite core (internal, no coefficient claimed).

  Sharpens the owner-transversal counting core (PR #20):
  * exact internal capacity `|Δ⁺(S)| = C(|S|,2)` for Sidon `S`
    (the earlier `2|Δ⁺(S)| ≤ |S|²` loses exactly the diagonal);
  * sum transversal `|L + R| = |L|·|R|` for disjoint end clusters;
  * present count `≤ C(|L|,2) + C(|R|,2) + |W ∩ bulkTouchDiffs|`,
    so at equal cluster size `w` counting alone forces only
    `present - w(w-1)` bulk owners — `O(N^{1/4})`, not `Θ(√N)`;
  * internal-owner triple injection: owners of wrap values inside `L`
    inject into ordered pairs `(l,a) ∈ L × L` with `l + a ≤ s_L`
    (solution of `l + a + (N - r) = b`), the finite form of the
    profile coefficient `F(τ) = (1+τ)e^{-τ}` range bound.

  This does NOT prove a uniform ε, ML/OWN, or any coefficient bound.
  The remaining gate is location/profile alignment of owners, not count.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace BulkTouch

/-- Sidon in difference form (same as WrapOwnership / OwnerTransversal). -/
def IsSidonDiff (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a - b = c - d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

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
  rcases hA y hy x hx y' hy' x' hx' h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h2, h1⟩
  · omega

/-- Exact internal capacity: a Sidon set `S` has exactly `C(|S|,2)`
positive differences.  Sharpens `2|Δ⁺(S)| ≤ |S|²` by the diagonal. -/
theorem card_posDiffs_eq_choose {S : Finset ℤ} (hS : IsSidonDiff S) :
    (posDiffs S).card = S.card.choose 2 := by
  rw [posDiffs, Finset.card_image_of_injOn]
  · exact Finset.card_product_filter_lt
  · intro p hp q hq hpq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
    have h := owner_unique hS hp.1.1 hp.1.2 hq.1.1 hq.1.2 hpq (by omega)
    exact Prod.ext h.1 h.2

/-- Sum transversal: sums `l + r` for `l ∈ L`, `r ∈ R` are all distinct
when `L, R` are disjoint subsets of a Sidon set.  Hence `|L + R| = |L||R|`;
equivalently the representation `s = b - (N - r)` used in the triple
injection below is unique. -/
theorem card_image_add_LR {A L R : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hdisj : Disjoint L R) :
    ((L ×ˢ R).image fun p => p.1 + p.2).card = L.card * R.card := by
  rw [Finset.card_image_of_injOn, Finset.card_product]
  intro p hp q hq hpq
  rw [Finset.mem_coe, Finset.mem_product] at hp hq
  have hpq' : p.1 + p.2 = q.1 + q.2 := hpq
  have hdiff : p.1 - q.2 = q.1 - p.2 := by omega
  rcases hA p.1 (hL hp.1) q.2 (hR hq.2) q.1 (hL hq.1) p.2 (hR hp.2) hdiff
    with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2.symm
  · -- p.1 = p.2 ∈ L ∩ R, contradicting disjointness
    exfalso
    have hmem : p.1 ∈ L ∩ R := Finset.mem_inter.mpr ⟨hp.1, h1 ▸ hp.2⟩
    rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
    rw [hdisj] at hmem
    exact Finset.notMem_empty p.1 hmem

/-- Owner-transversal counting core (as in PR #20): under separation,
every present wrap value is owned inside `L`, inside `R`, or by a
bulk-touching pair. -/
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
    · rw [Finset.mem_union] at hxbulk hybulk
      rcases hxbulk with hxL | hxR <;> rcases hybulk with hyL | hyR
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (mem_posDiffs.mpr ⟨x, hxL, y, hyL, hlt, hu_eq⟩))
      · exfalso
        have h1 := hsep x hxL y hyR
        have h2 := hW u huW
        omega
      · exfalso
        have h1 := hsep y hyL x hxR
        have h2 := hW u huW
        omega
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (mem_posDiffs.mpr ⟨x, hxR, y, hyR, hlt, hu_eq⟩))
    · refine Finset.mem_union_right _ ?_
      simp only [bulkTouchDiffs, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product]
      exact ⟨(x, y), ⟨⟨hxA, hyA⟩, hlt, Or.inr hybulk⟩, hu_eq⟩
  · refine Finset.mem_union_right _ ?_
    simp only [bulkTouchDiffs, Finset.mem_image, Finset.mem_filter,
      Finset.mem_product]
    exact ⟨(x, y), ⟨⟨hxA, hyA⟩, hlt, Or.inl hxbulk⟩, hu_eq⟩

/-- Sharpened present bound with exact internal capacities and the bulk
term restricted to wrap values: at `|L| = |R| = w`,
`present ≤ w(w-1) + |W ∩ bulkTouchDiffs|`, so counting alone forces
only `present - w(w-1)` bulk owners. -/
theorem present_le_choose_add_bulk {A L R : Finset ℤ} {N B : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r - l)
    (hW : ∀ u ∈ wrapSet L R N, u ≤ B) :
    ((wrapSet L R N) ∩ posDiffs A).card ≤
      L.card.choose 2 + R.card.choose 2 +
        ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card := by
  have hsub : (wrapSet L R N) ∩ posDiffs A ⊆
      posDiffs L ∪ posDiffs R ∪ ((wrapSet L R N) ∩ bulkTouchDiffs A L R) := by
    intro u hu
    have hu' := present_subset hL hR hsep hW hu
    rw [Finset.mem_union, Finset.mem_union] at hu'
    rcases hu' with (h | h) | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    · exact Finset.mem_union_right _
        (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1, h⟩)
  have hSidonL : IsSidonDiff L :=
    fun a ha b hb c hc d hd h => hA a (hL ha) b (hL hb) c (hL hc) d (hL hd) h
  have hSidonR : IsSidonDiff R :=
    fun a ha b hb c hc d hd h => hA a (hR ha) b (hR hb) c (hR hc) d (hR hd) h
  calc ((wrapSet L R N) ∩ posDiffs A).card
      ≤ (posDiffs L ∪ posDiffs R ∪
          ((wrapSet L R N) ∩ bulkTouchDiffs A L R)).card :=
        Finset.card_le_card hsub
    _ ≤ (posDiffs L ∪ posDiffs R).card +
          ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card :=
        Finset.card_union_le _ _
    _ ≤ ((posDiffs L).card + (posDiffs R).card) +
          ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card := by
        have := Finset.card_union_le (posDiffs L) (posDiffs R)
        omega
    _ = L.card.choose 2 + R.card.choose 2 +
          ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card := by
        rw [card_posDiffs_eq_choose hSidonL, card_posDiffs_eq_choose hSidonR]

/-- Internal-owner triple injection (left cluster).  A wrap value owned
inside `L` satisfies `l + a + (N - r) = b` for its wrap pair `(l, r)` and
owner `(a, b)`, hence `l + a ≤ s_L` when `L ⊆ (-∞, s_L]` and `R ⊆ (-∞, N)`.
The map `u ↦ (l, a)` is injective by the sum transversal
(`b + r = a + l + N` determines `(b, r)`), so internal owners are bounded
by the number of ordered pairs in `L × L` with sum at most `s_L` — the
finite form of the profile range coefficient `F(τ) = (1+τ)e^{-τ}`. -/
theorem card_internal_le_pairs {A L R : Finset ℤ} {N sL : ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A) (hdisj : Disjoint L R)
    (hLle : ∀ b ∈ L, b ≤ sL) (hRlt : ∀ r ∈ R, r < N) :
    ((wrapSet L R N) ∩ posDiffs L).card ≤
      ((L ×ˢ L).filter fun p => p.1 + p.2 ≤ sL).card := by
  -- For each internal present value, choose wrap pair and owner.
  have hex : ∀ u ∈ (wrapSet L R N) ∩ posDiffs L,
      ∃ l ∈ L, ∃ r ∈ R, ∃ a ∈ L, ∃ b ∈ L,
        a < b ∧ b - a = u ∧ l + N - r = u := by
    intro u hu
    rw [Finset.mem_inter] at hu
    obtain ⟨huW, huΔ⟩ := hu
    rw [wrapSet, Finset.mem_image] at huW
    obtain ⟨⟨l, r⟩, hlr, hlu⟩ := huW
    rw [Finset.mem_product] at hlr
    rw [mem_posDiffs] at huΔ
    obtain ⟨a, ha, b, hb, hlt, hu_eq⟩ := huΔ
    exact ⟨l, hlr.1, r, hlr.2, a, ha, b, hb, hlt, hu_eq, hlu⟩
  choose! l hl r hr a ha b hb hlt howner hwrap using hex
  apply Finset.card_le_card_of_injOn (fun u => (l u, a u))
  · intro u hu
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hl u hu, ha u hu⟩, ?_⟩
    have h1 : l u + a u = b u - (N - r u) := by
      have := howner u hu
      have := hwrap u hu
      omega
    have h2 := hLle (b u) (hb u hu)
    have h3 := hRlt (r u) (hr u hu)
    show l u + a u ≤ sL
    omega
  · intro u hu u' hu' hEq
    rw [Finset.mem_coe] at hu hu'
    simp only [Prod.mk.injEq] at hEq
    obtain ⟨hl_eq, ha_eq⟩ := hEq
    -- b + r = a + l + N = b' + r' determines (b, r) by sum transversal
    have hsum : b u + r u = b u' + r u' := by
      have h1 := howner u hu
      have h2 := hwrap u hu
      have h3 := howner u' hu'
      have h4 := hwrap u' hu'
      omega
    have hdiff : b u - r u' = b u' - r u := by omega
    rcases hA (b u) (hL (hb u hu)) (r u') (hR (hr u' hu'))
        (b u') (hL (hb u' hu')) (r u) (hR (hr u hu)) hdiff
      with ⟨hb_eq, hr_eq⟩ | ⟨hb_eq, hr_eq⟩
    · have h1 := howner u hu
      have h2 := howner u' hu'
      omega
    · -- b u = r u ∈ L ∩ R, contradiction
      exfalso
      have hmem : b u ∈ L ∩ R :=
        Finset.mem_inter.mpr ⟨hb u hu, hb_eq ▸ hr u hu⟩
      rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
      rw [hdisj] at hmem
      exact Finset.notMem_empty (b u) hmem

/-- Difference sets of disjoint subclusters of a Sidon set are disjoint:
a positive difference has a unique owner pair, so it cannot be owned
inside two disjoint subclusters.  This is the finite difference-budget
input that distribution-only (pair-count) tail pricing lacks: congruent
multi-scale clusters repeat differences and are not Sidon. -/
theorem posDiffs_disjoint_of_disjoint {A S₁ S₂ : Finset ℤ}
    (hA : IsSidonDiff A) (h₁ : S₁ ⊆ A) (h₂ : S₂ ⊆ A)
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (posDiffs S₁) (posDiffs S₂) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_posDiffs] at hu₁ hu₂
  obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu₁
  obtain ⟨x', hx', y', hy', hlt', hu_eq'⟩ := hu₂
  have h := owner_unique hA (h₁ hx) (h₁ hy) (h₂ hx') (h₂ hy')
    (by omega) (by omega)
  have hmem : x ∈ S₁ ∩ S₂ :=
    Finset.mem_inter.mpr ⟨hx, h.1 ▸ hx'⟩
  rw [Finset.disjoint_iff_inter_eq_empty] at hdisj
  rw [hdisj] at hmem
  exact Finset.notMem_empty x hmem

/-- Difference budget over a family of pairwise disjoint subclusters:
the sum of their internal difference counts is at most the total
difference count of the ambient Sidon set.  Dyadic location shells of an
atom cluster therefore cannot each spend a fresh shell capacity. -/
theorem sum_card_posDiffs_le {A : Finset ℤ} {ι : Type*} {s : Finset ι}
    {S : ι → Finset ℤ} (hA : IsSidonDiff A)
    (hsub : ∀ i ∈ s, S i ⊆ A)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (S i) (S j)) :
    ∑ i ∈ s, (posDiffs (S i)).card ≤ (posDiffs A).card := by
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Disjoint (posDiffs (S i)) (posDiffs (S j)) := by
    intro i hi j hj hij
    exact posDiffs_disjoint_of_disjoint hA (hsub i hi) (hsub j hj)
      (hdisj i hi j hj hij)
  rw [← Finset.card_biUnion hpair]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_biUnion] at hu
  obtain ⟨i, hi, hu⟩ := hu
  rw [mem_posDiffs] at hu ⊢
  obtain ⟨x, hx, y, hy, hlt, hu_eq⟩ := hu
  exact ⟨x, hsub i hi hx, y, hsub i hi hy, hlt, hu_eq⟩

/-- Shell deficit (finite C-ALIGN core).  For subclusters `L₁ ⊆ L`,
`R₁ ⊆ R` with wrap values `W₁` bounded by `S`, every wrap value in the
tail `(t, S]` is either missing from `Δ(A)`, owned inside `L` or `R`
with difference in the shell `(t, S]`, or bulk-owned.  Hence
`tail ≤ bulk + missing + shell_L + shell_R`: a uniform shell deficit
`tail - shell_L - shell_R ≥ δ w²` at some subcluster scale/threshold
forces `Θ(w²)` bulk owners (alignment deficit for internal owners),
modulo the missing-present term.  No coefficient is claimed here; the
scale-selection inequality is the residual stated in
`research/ALIGN-DEFICIT.md`. -/
theorem shell_deficit_le_bulk_add_missing {A L R L₁ R₁ : Finset ℤ}
    {N B t S : ℤ}
    (hL : L ⊆ A) (hR : R ⊆ A) (hL₁ : L₁ ⊆ L) (hR₁ : R₁ ⊆ R)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r - l)
    (hW : ∀ u ∈ wrapSet L R N, u ≤ B)
    (hS : ∀ u ∈ wrapSet L₁ R₁ N, u ≤ S) :
    ((wrapSet L₁ R₁ N).filter fun u => t < u).card ≤
      ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card +
      ((wrapSet L₁ R₁ N) \ posDiffs A).card +
      ((posDiffs L).filter fun u => t < u ∧ u ≤ S).card +
      ((posDiffs R).filter fun u => t < u ∧ u ≤ S).card := by
  have hmono : wrapSet L₁ R₁ N ⊆ wrapSet L R N := by
    intro u hu
    rw [wrapSet, Finset.mem_image] at hu ⊢
    obtain ⟨⟨l, r⟩, hlr, hlu⟩ := hu
    rw [Finset.mem_product] at hlr
    exact ⟨⟨l, r⟩, Finset.mem_product.mpr ⟨hL₁ hlr.1, hR₁ hlr.2⟩, hlu⟩
  have hsub : (wrapSet L₁ R₁ N).filter (fun u => t < u) ⊆
      ((wrapSet L R N) ∩ bulkTouchDiffs A L R) ∪
      ((wrapSet L₁ R₁ N) \ posDiffs A) ∪
      ((posDiffs L).filter fun u => t < u ∧ u ≤ S) ∪
      ((posDiffs R).filter fun u => t < u ∧ u ≤ S) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huW₁, htu⟩ := hu
    by_cases hpres : u ∈ posDiffs A
    · have h := present_subset hL hR hsep hW
        (Finset.mem_inter.mpr ⟨hmono huW₁, hpres⟩)
      rw [Finset.mem_union, Finset.mem_union] at h
      rcases h with (h | h) | h
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨h, htu, hS u huW₁⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨h, htu, hS u huW₁⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨hmono huW₁, h⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huW₁, hpres⟩)))
  calc ((wrapSet L₁ R₁ N).filter fun u => t < u).card
      ≤ (((wrapSet L R N) ∩ bulkTouchDiffs A L R) ∪
          ((wrapSet L₁ R₁ N) \ posDiffs A) ∪
          ((posDiffs L).filter fun u => t < u ∧ u ≤ S) ∪
          ((posDiffs R).filter fun u => t < u ∧ u ≤ S)).card :=
        Finset.card_le_card hsub
    _ ≤ ((wrapSet L R N) ∩ bulkTouchDiffs A L R).card +
          ((wrapSet L₁ R₁ N) \ posDiffs A).card +
          ((posDiffs L).filter fun u => t < u ∧ u ≤ S).card +
          ((posDiffs R).filter fun u => t < u ∧ u ≤ S).card := by
        have h1 := Finset.card_union_le
          (((wrapSet L R N) ∩ bulkTouchDiffs A L R) ∪
            ((wrapSet L₁ R₁ N) \ posDiffs A) ∪
            ((posDiffs L).filter fun u => t < u ∧ u ≤ S))
          ((posDiffs R).filter fun u => t < u ∧ u ≤ S)
        have h2 := Finset.card_union_le
          (((wrapSet L R N) ∩ bulkTouchDiffs A L R) ∪
            ((wrapSet L₁ R₁ N) \ posDiffs A))
          ((posDiffs L).filter fun u => t < u ∧ u ≤ S)
        have h3 := Finset.card_union_le
          ((wrapSet L R N) ∩ bulkTouchDiffs A L R)
          ((wrapSet L₁ R₁ N) \ posDiffs A)
        omega


end BulkTouch

#print axioms BulkTouch.card_posDiffs_eq_choose
#print axioms BulkTouch.card_image_add_LR
#print axioms BulkTouch.present_le_choose_add_bulk
#print axioms BulkTouch.card_internal_le_pairs
#print axioms BulkTouch.posDiffs_disjoint_of_disjoint
#print axioms BulkTouch.sum_card_posDiffs_le
#print axioms BulkTouch.shell_deficit_le_bulk_add_missing
