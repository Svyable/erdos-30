/-
  Erdős #30 — Joint 2 hole sum-frontier: profile-scale kill
  (research, internal; NO ε, NO δ, NO D-gap, NO coefficient claimed).

  Stacked on PR #59 (`research/joint2-hole-frontier-dec12`), which defined
  the sum-frontier `F_L(x) = (x + L) ∩ (A + A)` and proved the separated
  budget `Σ_{x ∈ H} |F_L(x)| ≤ |I|` for frontier-separated holes whose
  translates land in a sum window `I`, naming the flip: profile-separated
  holes plus a short window with `Σ |F_L(x)| > |I|`, i.e. separated ratio
  approaching/exceeding `1` on profile-shaped near-extremal families.

  This file kills that flip at profile scale, by a factor of two.
  Mechanism (ordered-pair doubling / midpoint pairing): separated
  frontiers are pairwise disjoint subsets of `(A + A) ∩ I`, not merely of
  `I` (`sum_frontier_le_sumset_inter_of_separated`), and every non-diagonal
  sum in the window carries *two* ordered representations, so

      2 * |(A + A) ∩ I| ≤ repCount A I + |A|,

  where `repCount A I = #{(a, b) ∈ A × A : a + b ∈ I}` is the ordered
  representation count of the window.  The profile prediction for a
  near-extremal set at window length `ℓ = |I|` on the profile scale
  (`ℓ ≍ N^{3/4}`, aligned window `x + L ≈ N`) is `repCount ≈ ℓ`
  (average ordered representation count `≈ 1`, sum density `≈ 1/2`);
  exact computation on Bose–Chowla / shifted Bose–Chowla / Erdős–Turán /
  two-block-ruler families in `check.py` measures `repCount / ℓ ≈ 1.0`
  and max sum density `≈ 0.50` at `ℓ = N^{3/4}`.  Under the explicit
  averaged-profile hypothesis `repCount A I ≤ |I| + E`,

      2 * Σ_{x ∈ H} |F_L(x)| ≤ |I| + E + |A|
      (`frontier_kill_of_rep_budget`),

  so the separated ratio is at most `1/2 + (E + |A|) / (2|I|)`, bounded
  away from `1` whenever `E + |A| = o(|I|)`.  A flip
  `Σ |F_L(x)| > |I|` would force `2|I| < repCount A I + |A|`
  (`flip_requires_rep_failure`): the averaged profile would have to fail
  by a factor of two.  The frontier formulation therefore cannot flip
  independently of the profile; it collapses to the profile itself and
  is dead as a Joint-2 mechanism at profile scale.

  Scale boundary (exact computation, `check.py`): at `ℓ = N^{1/4}` the
  max sum density on Bose–Chowla is `≈ 0.93`, so the kill is genuinely
  scale-specific.  That regime cannot host the flip either: a cluster
  `L` with `|L| → ∞` has diameter `≥ |L|(|L|-1)/2` (distinct positive
  differences, written level), forcing `|I| ≥ diam L` up to the profile
  scale where the density cap applies, while the profile count in an
  `N^{1/4}` endpoint window is `O(1)`.  Small-scale saturation does
  occur and shows the hypothesis is essential: `A = {0,2,3}`,
  `L = {2,3}`, `H = {1}`, `I = {3,4}` has separated ratio exactly `1`
  with `repCount = 3 > |I| = 2` (examples at the end).

  Labels: [Lean] theorems below; [exact-computation] `check.py`;
  [open] deriving `E = o(|I|)` from Joint 1.  No coefficient claimed.
  Definition hygiene: `IsSidonSum` is the standard unordered-sum form
  (non-vacuity witness proved, progression rejected), not the degenerate
  difference predicate repaired in PRs #48/#51–#54.  Note the doubling
  inequality itself needs no Sidon hypothesis: ordered representations
  pair up for any `A`.  Conditional/spec-level internal research, not
  submission-ready.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Joint2FrontierProfile

/-- Standard Sidon property, unordered-sum form (as in PR #59). -/
def IsSidonSum (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The sumset `A + A` (as in PR #59). -/
def sumset (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 + p.2

/-- Sum-frontier of hole `x` over cluster `L` (as in PR #59). -/
def frontier (A L : Finset ℤ) (x : ℤ) : Finset ℤ :=
  (L.image fun l => x + l) ∩ sumset A

/-- Frontier-separated holes over `L` (as in PR #59). -/
def FrontierSeparated (L H : Finset ℤ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∀ l ∈ L, ∀ l' ∈ L, x + l ≠ y + l'

/-- Ordered representation count of a sum window `I`:
`#{(a, b) ∈ A × A : a + b ∈ I}`.  The averaged-profile hypothesis is a
bound on this quantity; see `repCount_eq_sum_filter` for its
interval-count form `Σ_{a ∈ A} |A ∩ (I - a)|`. -/
def repCount (A I : Finset ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ I).card

/-- Non-vacuity witness: a genuine Sidon set of size `6`. -/
theorem sidon_witness : IsSidonSum {0, 1, 4, 10, 12, 17} := by
  unfold IsSidonSum
  decide

/-- The definition rejects a 3-term progression. -/
theorem not_sidon_witness : ¬ IsSidonSum {0, 1, 2} := by
  unfold IsSidonSum
  decide

theorem mem_sumset {A : Finset ℤ} {s : ℤ} :
    s ∈ sumset A ↔ ∃ a ∈ A, ∃ b ∈ A, a + b = s := by
  constructor
  · intro hs
    rw [sumset, Finset.mem_image] at hs
    obtain ⟨p, hp, hps⟩ := hs
    rw [Finset.mem_product] at hp
    exact ⟨p.1, hp.1, p.2, hp.2, hps⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    rw [sumset, Finset.mem_image]
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩

/-- **Separated refinement of PR #59.**  Frontier-separated holes have
pairwise disjoint frontiers inside `(A + A) ∩ I`, not merely inside
`I`: total frontier size is at most the number of *realised sums* in
the window.  This is where the factor of two enters: realised sums have
density at most `≈ 1/2` at profile scale, not `1`. -/
theorem sum_frontier_le_sumset_inter_of_separated {A L H I : Finset ℤ}
    (hsep : FrontierSeparated L H)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I) :
    ∑ x ∈ H, (frontier A L x).card ≤ (sumset A ∩ I).card := by
  have hdisj : (H : Set ℤ).Pairwise
      (fun x y => Disjoint (frontier A L x) (frontier A L y)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe] at hx hy
    rw [Finset.disjoint_left]
    intro s hsx hsy
    obtain ⟨hsimgx, -⟩ := Finset.mem_inter.mp hsx
    obtain ⟨hsimgy, -⟩ := Finset.mem_inter.mp hsy
    rw [Finset.mem_image] at hsimgx hsimgy
    obtain ⟨l, hl, rfl⟩ := hsimgx
    obtain ⟨l', hl', hEq⟩ := hsimgy
    exact hsep x hx y hy hxy l hl l' hl' hEq.symm
  have hsub : H.biUnion (frontier A L) ⊆ sumset A ∩ I := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨x, hx, hsx⟩ := hs
    obtain ⟨hsimg, hssum⟩ := Finset.mem_inter.mp hsx
    rw [Finset.mem_image] at hsimg
    obtain ⟨l, hl, rfl⟩ := hsimg
    exact Finset.mem_inter.mpr ⟨hssum, hI x hx l hl⟩
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- **Ordered-pair doubling.**  Every sum in the window carries two
ordered representations, except diagonal sums `2a`, of which there are
at most `|A|`.  No Sidon hypothesis is needed: representations pair up
by swapping coordinates.  Equivalently, sum density in any window is at
most half the average ordered representation count, up to `|A|`. -/
theorem two_mul_card_sumset_inter_le_repCount_add_card (A I : Finset ℤ) :
    2 * (sumset A ∩ I).card ≤ repCount A I + A.card := by
  classical
  set S := sumset A ∩ I with hS
  -- Per-sum bound: `2 ≤ r(s) + [s is a diagonal sum]`.
  have hper : ∀ s ∈ S,
      2 ≤ ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card
        + (if s ∈ A.image (fun a => 2 * a) then 1 else 0) := by
    intro s hs
    obtain ⟨hssum, -⟩ := Finset.mem_inter.mp hs
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sumset.mp hssum
    by_cases hdiag : a = b
    · subst hdiag
      have hmem : (a, a) ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s) := by
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, ha⟩, by omega⟩
      have h1 : 1 ≤ ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card :=
        Finset.card_pos.mpr ⟨(a, a), hmem⟩
      have himg : s ∈ A.image (fun a => 2 * a) := by
        rw [Finset.mem_image]
        exact ⟨a, ha, by omega⟩
      have hite : (if s ∈ A.image (fun a => 2 * a) then 1 else 0) = 1 := by
        simp [himg]
      omega
    · have hmem1 : (a, b) ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s) := by
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨ha, hb⟩, hab⟩
      have hmem2 : (b, a) ∈ (A ×ˢ A).filter (fun p => p.1 + p.2 = s) := by
        rw [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hb, ha⟩, by omega⟩
      have hne : (a, b) ≠ (b, a) := by
        intro h
        exact hdiag (Prod.ext_iff.mp h).1
      have h2 : 2 ≤ ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card :=
        Finset.one_lt_card.mpr ⟨(a, b), hmem1, (b, a), hmem2, hne⟩
      omega
  -- Sum the per-sum bound over the window.
  have hsum : ∑ _s ∈ S, 2 ≤
      (∑ s ∈ S, ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card)
        + ∑ s ∈ S, (if s ∈ A.image (fun a => 2 * a) then 1 else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hper
  rw [Finset.sum_const] at hsum
  simp only [Nat.nsmul_eq_mul] at hsum
  -- Fibre count: representations of sums in `S` are at most `repCount`.
  have hfiber : (∑ s ∈ S, ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card)
      ≤ repCount A I := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    apply Finset.card_le_card
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, (Finset.mem_inter.mp hp.2).2⟩
  -- Diagonal sums in the window number at most `|A|`.
  have hdiag : (∑ s ∈ S, (if s ∈ A.image (fun a => 2 * a) then 1 else 0))
      ≤ A.card := by
    rw [Finset.sum_boole]
    calc (S.filter fun s => s ∈ A.image (fun a => 2 * a)).card
        ≤ (A.image (fun a => 2 * a)).card :=
          Finset.card_le_card (fun s hs => (Finset.mem_filter.mp hs).2)
      _ ≤ A.card := Finset.card_image_le
  omega

/-- **Profile form of the representation count.**  `repCount A I` is the
sum over `a ∈ A` of the count of `A` in the reflected window `I - a`:
the averaged-profile hypothesis `repCount A I ≤ |I| + E` says exactly
that these reflected interval counts average to the uniform prediction
`|I| / |A|` per point, up to total error `E`. -/
theorem repCount_eq_sum_filter (A I : Finset ℤ) :
    repCount A I = ∑ a ∈ A, (A.filter fun b => a + b ∈ I).card := by
  classical
  have hfiber := Finset.sum_card_fiberwise_eq_card_filter
    ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ I) A Prod.fst
  have hfilter : ((A ×ˢ A).filter fun p => p.1 + p.2 ∈ I).filter
        (fun p => p.1 ∈ A)
      = (A ×ˢ A).filter fun p => p.1 + p.2 ∈ I := by
    apply Finset.filter_true_of_mem
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    exact hp.1.1
  rw [hfilter] at hfiber
  rw [repCount, ← hfiber]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.card_bij (fun p _ => p.2)
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
    rw [Finset.mem_filter]
    exact ⟨hp.1.1.2, by rw [← hp.2]; exact hp.1.2⟩
  · intro p hp q hq hpq
    rw [Finset.mem_filter] at hp hq
    exact Prod.ext (by rw [hp.2, hq.2]) hpq
  · intro b hb
    rw [Finset.mem_filter] at hb
    exact ⟨(a, b), by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨⟨ha, hb.1⟩, hb.2⟩, rfl⟩, rfl⟩

/-- **Frontier kill under the averaged-profile budget.**  If the window's
ordered representation count is at most `|I| + E` (profile prediction
`≈ |I|` at profile scale), separated total frontier is at most
`(|I| + E + |A|) / 2`: ratio at most `1/2 + (E + |A|) / (2|I|)`,
bounded away from the flip value `1` when `E + |A| = o(|I|)`. -/
theorem frontier_kill_of_rep_budget {A L H I : Finset ℤ} {E : ℕ}
    (hsep : FrontierSeparated L H)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I)
    (hrep : repCount A I ≤ I.card + E) :
    2 * (∑ x ∈ H, (frontier A L x).card) ≤ I.card + E + A.card := by
  have h1 := sum_frontier_le_sumset_inter_of_separated (A := A) hsep hI
  have h2 := two_mul_card_sumset_inter_le_repCount_add_card A I
  omega

/-- Finite ratio form: if the profile error plus `|A|` is at most half
the window, separated ratio is at most `3/4` — a fixed margin below the
flip value `1`, with no asymptotic input. -/
theorem frontier_ratio_le_three_quarters {A L H I : Finset ℤ} {E : ℕ}
    (hsep : FrontierSeparated L H)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I)
    (hrep : repCount A I ≤ I.card + E)
    (hsmall : 2 * (E + A.card) ≤ I.card) :
    4 * (∑ x ∈ H, (frontier A L x).card) ≤ 3 * I.card := by
  have h := frontier_kill_of_rep_budget hsep hI hrep
  omega

/-- **Flip requires profile failure.**  Contrapositive form: any
separated configuration beating the window (`Σ |F_L(x)| > |I|`, the
PR #59 flip) forces the ordered representation count to exceed twice
the window size up to `|A|` — the averaged profile must fail by a
factor of two.  The frontier route has no independent flip. -/
theorem flip_requires_rep_failure {A L H I : Finset ℤ}
    (hsep : FrontierSeparated L H)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I)
    (hflip : I.card < ∑ x ∈ H, (frontier A L x).card) :
    2 * I.card < repCount A I + A.card := by
  have h1 := sum_frontier_le_sumset_inter_of_separated (A := A) hsep hI
  have h2 := two_mul_card_sumset_inter_le_repCount_add_card A I
  omega

/-- Boundary/saturation control: at small scale the separated ratio
`1` *is* attained (`A = {0,2,3}`, `L = {2,3}`, hole `H = {1}`,
window `I = {3,4}`), and the representation budget fails there
(`repCount = 3 > |I| = 2`).  The profile hypothesis and the profile
scale are essential; there is no unconditional kill. -/
example :
    IsSidonSum {0, 2, 3}
      ∧ FrontierSeparated {2, 3} {1}
      ∧ (∑ x ∈ ({1} : Finset ℤ), (frontier {0, 2, 3} {2, 3} x).card)
          = ({3, 4} : Finset ℤ).card
      ∧ repCount {0, 2, 3} {3, 4} = 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsSidonSum; decide
  · unfold FrontierSeparated; decide
  · decide
  · decide

/-- Boundary control: empty hole set, empty cluster. -/
example (A : Finset ℤ) : ∑ x ∈ (∅ : Finset ℤ), (frontier A ∅ x).card = 0 := by
  simp

end Joint2FrontierProfile

#print axioms Joint2FrontierProfile.sidon_witness
#print axioms Joint2FrontierProfile.sum_frontier_le_sumset_inter_of_separated
#print axioms Joint2FrontierProfile.two_mul_card_sumset_inter_le_repCount_add_card
#print axioms Joint2FrontierProfile.repCount_eq_sum_filter
#print axioms Joint2FrontierProfile.frontier_kill_of_rep_budget
#print axioms Joint2FrontierProfile.frontier_ratio_le_three_quarters
#print axioms Joint2FrontierProfile.flip_requires_rep_failure
