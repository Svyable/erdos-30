/-
  Erdős #30 — Joint 2 hole sum-frontier coupling
  (research, internal; NO ε, NO δ, NO D-gap, NO coefficient claimed).

  New definition.  For a Sidon set `A`, a cluster `L ⊆ A` (in the
  application an endpoint cluster) and a candidate hole `x`, the
  *sum-frontier* of `x` over `L` is

      F_L(x) = (x + L) ∩ (A + A),

  the translates of the cluster by the hole that are already realised
  as sums of two points of `A`.  A hole with large frontier is
  "sum-blocked" at many cluster translates: each `s ∈ F_L(x)` is a
  sum collision `x + l = a + b`.  This is location data the
  translation-invariant lag counts drop: it depends on where `x`
  sits relative to `L` and to the sumset, not on lag multiplicities.

  The coupling mechanism is exact and elementary: two distinct holes
  share **at most one** frontier point.  Indeed `s ∈ (x+L) ∩ (y+L)`
  gives `s - x, s - y ∈ L ⊆ A`, a pair in `A` at lag `|x - y|`; a
  second shared point `t` gives a second such pair, and Sidon
  (sum form) forces `s = t` when `x ≠ y`.  Hence, for any finite
  hole set `H`,

      Σ_{x ∈ H} |F_L(x)| ≤ |A + A| + C(|H|, 2)          (budget)

  and, localising to a sum window `I ⊇ x + L` for all `x ∈ H`,

      Σ_{x ∈ H} |F_L(x)| ≤ |I| + C(|H|, 2).              (localised)

  The pair term is the price of sharing.  It vanishes for
  *frontier-separated* holes: if no two distinct holes differ by a
  lag realised inside `L` (equivalently `x + l ≠ y + l'` for all
  `x ≠ y` in `H`, `l, l' ∈ L`), the frontiers are pairwise disjoint
  and `Σ |F_L(x)| ≤ |I|` exactly.  Endpoint clusters spend many
  short lags, so frontier-separated hole sets are forced sparse;
  quantifying that tradeoff against a profile-forced frontier lower
  bound is the open Joint-2 content.  No such lower bound is proved
  or claimed here.

  Tightness/boundary: at `H = L = A` every frontier is all of `x + A`
  (`frontier_eq_card_of_mem`), and the concrete control
  `A = {0,1,4}` saturates the budget with equality, so the pair term
  cannot be removed in general.  Falsifier: without Sidon, sharing
  `2` occurs (`A = L = {0,1,2}`, holes `0, 1`).

  Definition hygiene: `IsSidonSum` is the standard unordered-sum
  form, with a proved non-vacuity witness of size `6`
  (`sidon_witness`) and a rejected progression (`not_sidon_witness`).
  It is NOT the degenerate difference predicate repaired in
  PRs #48/#51–#54.  Conditional/spec-level internal research, not
  submission-ready.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Tauto

namespace Joint2HoleFrontier

/-- Standard Sidon property, unordered-sum form (repeated summands
allowed).  Non-vacuous: see `sidon_witness`. -/
def IsSidonSum (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The sumset `A + A`. -/
def sumset (A : Finset ℤ) : Finset ℤ :=
  (A ×ˢ A).image fun p => p.1 + p.2

/-- Sum-frontier of hole `x` over cluster `L`:
translates `x + l` already realised as sums from `A`. -/
def frontier (A L : Finset ℤ) (x : ℤ) : Finset ℤ :=
  (L.image fun l => x + l) ∩ sumset A

/-- Holes `H` are frontier-separated over `L` if no two distinct
holes differ by a lag realised inside `L`, stated in translate form:
`x + l ≠ y + l'` whenever `x ≠ y`. -/
def FrontierSeparated (L H : Finset ℤ) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, x ≠ y → ∀ l ∈ L, ∀ l' ∈ L, x + l ≠ y + l'

/-- Non-vacuity witness: a genuine Sidon set of size `6`
(one half of the homometric pair). -/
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

/-- **Sharing cap.**  Distinct holes share at most one frontier
point.  Mechanism: two shared points give two pairs in `L ⊆ A` at
the same lag `x - y`; sum-Sidon identifies them. -/
theorem frontier_inter_card_le_one {A L : Finset ℤ} (hL : L ⊆ A)
    (hA : IsSidonSum A) {x y : ℤ} (hxy : x ≠ y) :
    (frontier A L x ∩ frontier A L y).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro s hs t ht
  obtain ⟨hsx, hsy⟩ := Finset.mem_inter.mp hs
  obtain ⟨htx, hty⟩ := Finset.mem_inter.mp ht
  rw [frontier, Finset.mem_inter, Finset.mem_image] at hsx htx hsy hty
  obtain ⟨⟨lx, hlx, hlsx⟩, -⟩ := hsx
  obtain ⟨⟨mx, hmx, hmtx⟩, -⟩ := htx
  obtain ⟨⟨ly, hly, hlsy⟩, -⟩ := hsy
  obtain ⟨⟨my, hmy, hmty⟩, -⟩ := hty
  -- `lx + my = ly + mx`, all four points in `A`.
  have hsum : lx + my = ly + mx := by omega
  rcases hA lx (hL hlx) my (hL hmy) ly (hL hly) mx (hL hmx) hsum with
    ⟨h1, -⟩ | ⟨h1, -⟩
  · -- `lx = ly` forces `x = y`, excluded.
    exfalso
    apply hxy
    omega
  · -- `lx = mx` forces `s = t`.
    omega

/-- Abstract counting spine: a family of finsets with pairwise
intersections of size `≤ 1` has total size at most the union size
plus one per pair of indices. -/
theorem sum_card_le_biUnion_add_choose {ι : Type*} [DecidableEq ι]
    (F : ι → Finset ℤ) (H : Finset ι)
    (hpair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → (F x ∩ F y).card ≤ 1) :
    ∑ x ∈ H, (F x).card ≤ (H.biUnion F).card + H.card.choose 2 := by
  revert hpair
  induction H using Finset.induction with
  | empty => intro _; simp
  | insert x H hx ih =>
    intro hpair
    have hpairH : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (F a ∩ F b).card ≤ 1 :=
      fun a ha b hb hab =>
        hpair a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab
    have ih' := ih hpairH
    rw [Finset.sum_insert hx, Finset.biUnion_insert, Finset.card_insert_of_notMem hx]
    have hchoose : (H.card + 1).choose 2 = H.card.choose 2 + H.card := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Nat.choose_succ_succ',
        Nat.choose_one_right, Nat.add_comm]
    rw [hchoose]
    -- `|F x| ≤ |(F x) \ ⋃_{y∈H} F y| + |H|`, since each `y` shares ≤ 1 point.
    have hsplit : (F x).card =
        (F x \ H.biUnion F).card + (F x ∩ H.biUnion F).card := by
      rw [← Finset.card_sdiff_add_card_inter]
    have hinter : (F x ∩ H.biUnion F).card ≤ H.card := by
      have hsub : F x ∩ H.biUnion F ⊆ H.biUnion fun y => F x ∩ F y := by
        intro s hs
        rw [Finset.mem_inter, Finset.mem_biUnion] at hs
        obtain ⟨hsx, y, hy, hsy⟩ := hs
        rw [Finset.mem_biUnion]
        exact ⟨y, hy, Finset.mem_inter.mpr ⟨hsx, hsy⟩⟩
      calc (F x ∩ H.biUnion F).card
          ≤ (H.biUnion fun y => F x ∩ F y).card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ H, (F x ∩ F y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ H, 1 := Finset.sum_le_sum fun y hy =>
            hpair x (Finset.mem_insert_self x H) y
              (Finset.mem_insert_of_mem hy) (fun h => hx (h ▸ hy))
        _ = H.card := by simp
    have hunion : (F x ∪ H.biUnion F).card =
        (H.biUnion F).card + (F x \ H.biUnion F).card := by
      have hset : F x ∪ H.biUnion F = H.biUnion F ∪ (F x \ H.biUnion F) := by
        ext s
        simp only [Finset.mem_union, Finset.mem_sdiff]
        tauto
      rw [hset, Finset.card_union_of_disjoint]
      rw [Finset.disjoint_left]
      intro s hs hsd
      exact (Finset.mem_sdiff.mp hsd).2 hs
    omega

/-- **Hole sum-frontier budget.**  For Sidon `A`, cluster `L ⊆ A`
and any hole set `H`, total frontier size is at most the sumset
size plus one per pair of holes. -/
theorem sum_frontier_card_le {A L H : Finset ℤ} (hL : L ⊆ A)
    (hA : IsSidonSum A) :
    ∑ x ∈ H, (frontier A L x).card ≤
      (sumset A).card + H.card.choose 2 := by
  have h := sum_card_le_biUnion_add_choose (frontier A L) H
    (fun x _ y _ hxy => frontier_inter_card_le_one hL hA hxy)
  have hsub : H.biUnion (frontier A L) ⊆ sumset A := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨x, -, hsx⟩ := hs
    exact (Finset.mem_inter.mp hsx).2
  exact le_trans h (Nat.add_le_add_right (Finset.card_le_card hsub) _)

/-- **Localised budget.**  If every translate `x + l` (`x ∈ H`,
`l ∈ L`) lands in a sum window `I`, the sumset size may be replaced
by `|I|`.  This is the form a profile argument must feed: a short
window, many holes, large frontiers. -/
theorem sum_frontier_card_le_of_subset {A L H I : Finset ℤ}
    (hL : L ⊆ A) (hA : IsSidonSum A)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I) :
    ∑ x ∈ H, (frontier A L x).card ≤ I.card + H.card.choose 2 := by
  have h := sum_card_le_biUnion_add_choose (frontier A L) H
    (fun x _ y _ hxy => frontier_inter_card_le_one hL hA hxy)
  have hsub : H.biUnion (frontier A L) ⊆ I := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨x, hx, hsx⟩ := hs
    obtain ⟨hsimg, -⟩ := Finset.mem_inter.mp hsx
    rw [Finset.mem_image] at hsimg
    obtain ⟨l, hl, rfl⟩ := hsimg
    exact hI x hx l hl
  exact le_trans h (Nat.add_le_add_right (Finset.card_le_card hsub) _)

/-- **Frontier-separated budget: no pair term.**  If distinct holes
differ by no lag realised inside `L`, frontiers are pairwise
disjoint and total frontier size is at most the window size. -/
theorem sum_frontier_card_le_of_separated {A L H I : Finset ℤ}
    (hsep : FrontierSeparated L H)
    (hI : ∀ x ∈ H, ∀ l ∈ L, x + l ∈ I) :
    ∑ x ∈ H, (frontier A L x).card ≤ I.card := by
  have hdisj : (H : Set ℤ).Pairwise (fun x y => Disjoint (frontier A L x) (frontier A L y)) := by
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
  have hsub : H.biUnion (frontier A L) ⊆ I := by
    intro s hs
    rw [Finset.mem_biUnion] at hs
    obtain ⟨x, hx, hsx⟩ := hs
    obtain ⟨hsimg, -⟩ := Finset.mem_inter.mp hsx
    rw [Finset.mem_image] at hsimg
    obtain ⟨l, hl, rfl⟩ := hsimg
    exact hI x hx l hl
  rw [← Finset.card_biUnion hdisj]
  exact Finset.card_le_card hsub

/-- Boundary/tightness mechanism: a point `x ∈ A` itself has full
frontier `|A|` over `L = A`.  Holes are exactly where this can fail;
the deficit `|A| - |F_A(x)|` is the sum-blocking defect of `x`. -/
theorem frontier_card_eq_of_mem {A : Finset ℤ} {x : ℤ} (hx : x ∈ A) :
    (frontier A A x).card = A.card := by
  have hsub : A.image (fun l => x + l) ⊆ sumset A := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨l, hl, rfl⟩ := hs
    rw [mem_sumset]
    exact ⟨x, hx, l, hl, rfl⟩
  rw [frontier, Finset.inter_eq_left.mpr hsub,
    Finset.card_image_of_injective _ (fun a b h => add_left_cancel h)]

/-- Concrete saturation control: `A = H = L = {0,1,4}` attains the
budget with equality (`9 = 6 + 3`), so the pair term is necessary
in general and this finite inequality alone yields no uniform gap. -/
example :
    ∑ x ∈ ({0, 1, 4} : Finset ℤ), (frontier {0, 1, 4} {0, 1, 4} x).card =
      (sumset {0, 1, 4}).card + ({0, 1, 4} : Finset ℤ).card.choose 2 := by
  decide

/-- Falsifier control: without Sidon, two holes can share two
frontier points; the sharing cap is exactly the Sidon input. -/
example :
    (frontier {0, 1, 2} {0, 1, 2} 0 ∩ frontier {0, 1, 2} {0, 1, 2} 1).card = 2 := by
  decide

/-- Boundary control: empty hole set, empty cluster. -/
example (A : Finset ℤ) : ∑ x ∈ (∅ : Finset ℤ), (frontier A ∅ x).card = 0 := by
  simp

end Joint2HoleFrontier

#print axioms Joint2HoleFrontier.sidon_witness
#print axioms Joint2HoleFrontier.frontier_inter_card_le_one
#print axioms Joint2HoleFrontier.sum_card_le_biUnion_add_choose
#print axioms Joint2HoleFrontier.sum_frontier_card_le
#print axioms Joint2HoleFrontier.sum_frontier_card_le_of_subset
#print axioms Joint2HoleFrontier.sum_frontier_card_le_of_separated
#print axioms Joint2HoleFrontier.frontier_card_eq_of_mem
