import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Erdős #241 — Green (2001) B₃ bound: combinatorial core (PURE)

First finished piece toward `erdos_241.variants.upper_bound`
(Green, *The number of squares and B_h[g] sets*, Acta Arith. 100 (2001),
365–390, Theorem 17: `f(N) ≤ ((7/2)^(1/3) + o(1)) N^(1/3)`).

This file proves, unconditionally and with no analytic input, the exact
combinatorial input to Green's Fourier argument:

* `GreenB3.tripleCount_le` — Green's intermediate bound
  `A ∗ A ∗ A (x) ≤ 2 (1 + |A| · A(x))`, i.e.
  `#{a+b-c = x} ≤ 2 (1 + |A| · 1_A(x))` for a B₃ set `A ⊆ ℤ`.
* `GreenB3.green_lemma16` — Green Lemma 16:
  `A ∗ A ∗ A ∗ A (x) ≤ 2|A| (1 + (A ∗ A)(x))`, i.e.
  `#{a+b-c-d = x} ≤ 2|A| (1 + #{a-c = x})`.
  (Green's `∗` is the alternating-sign correlation: `A∗A` counts
  differences `a-c`, `A∗A∗A` counts `a+b-c`, `A∗A∗A∗A` counts `a+b-c-d`.)
* `GreenB3.card_cube_le` — trivial counting bound `|A|³ ≤ 18N` for
  `A ⊆ [1,N]` B₃.
* `GreenB3.sum_diffCount_sq` / `GreenB3.sum_pairSumCount_sq` — energy
  identities `Σ_x r_{A-A}(x)² = #{a+b=c+d} = Σ_s r_{A+A}(s)²`.
* `GreenB3.isB3_image_natCast` — bridge from the ℕ-multiset B₃ hypothesis
  (the form used e.g. in the `nil-commits/Arithmetica4` CLAIM
  `sidon_b3_upper_bound_beats_green`, statement checked 2026-12-12 at
  commit `7761646c406726d6cff80b04037c7420577545fa`; that claim is NOT
  independently verified here) to the ℤ `IsB3` used below. This file is
  independent audit support / a non-duplicative finished piece: it does
  not reprove or assume any claimed upper bound.

Residual wall (not in this file): Green's Theorem 12 low-frequency
Fourier energy lower bound `E(X) ≥ (1/7) N⁴ (1 - C(v/N + N²/X² + X²u²/(vN)))`
on `ℤ_{2N+v}` via the test function `p` (eq. (25), `γ(p) > 1/7`),
interval smoothing `I = {1,…,u}`, Parseval, and the parameter assembly
(§4/§6) yielding Theorem 17. No upper bound with constant `(7/2)^(1/3)`
is claimed here.
-/

open Finset

namespace GreenB3

/-- B₃ property for a finite set of integers: equal triple sums have equal
summand multisets. -/
def IsB3 (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A,
    a + b + c = d + e + f → ({a, b, c} : Multiset ℤ) = {d, e, f}

/-- Ordered/permutation form of the B₃ property. -/
def IsB3Perm (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, ∀ e ∈ A, ∀ f ∈ A,
    a + b + c = d + e + f →
      (a = d ∧ b = e ∧ c = f) ∨ (a = d ∧ b = f ∧ c = e) ∨
      (a = e ∧ b = d ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨
      (a = f ∧ b = d ∧ c = e) ∨ (a = f ∧ b = e ∧ c = d)

/-- Multiset equality of triples is exactly the six permutations. -/
theorem multiset_triple_eq_iff_perm {a b c d e f : ℤ} :
    ({a, b, c} : Multiset ℤ) = {d, e, f} ↔
      (a = d ∧ b = e ∧ c = f) ∨ (a = d ∧ b = f ∧ c = e) ∨
      (a = e ∧ b = d ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨
      (a = f ∧ b = d ∧ c = e) ∨ (a = f ∧ b = e ∧ c = d) := by
  constructor
  · intro h
    have ha : a ∈ ({d, e, f} : Multiset ℤ) := by rw [← h]; simp
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    -- In each case, cancel `a` from both sides and split the remaining pair.
    have pair_split : ∀ {u v w z : ℤ}, ({u, v} : Multiset ℤ) = {w, z} →
        (u = w ∧ v = z) ∨ (u = z ∧ v = w) := by
      intro u v w z huv
      have hu : u ∈ ({w, z} : Multiset ℤ) := by rw [← huv]; simp
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · left
        refine ⟨rfl, ?_⟩
        have := (Multiset.cons_inj_right u).mp huv
        exact Multiset.singleton_inj.mp this
      · right
        refine ⟨rfl, ?_⟩
        have h' : ({u, v} : Multiset ℤ) = {u, w} := by
          rw [huv]; exact Multiset.pair_comm w u
        have := (Multiset.cons_inj_right u).mp h'
        exact Multiset.singleton_inj.mp this
    rcases ha with rfl | rfl | rfl
    · have h2 : ({b, c} : Multiset ℤ) = {e, f} :=
        (Multiset.cons_inj_right a).mp h
      rcases pair_split h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · have h' : ({a, b, c} : Multiset ℤ) = {a, d, f} := by
        rw [h]; exact Multiset.cons_swap d a {f}
      have h2 : ({b, c} : Multiset ℤ) = {d, f} :=
        (Multiset.cons_inj_right a).mp h'
      rcases pair_split h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · have h' : ({a, b, c} : Multiset ℤ) = {a, d, e} := by
        rw [h]
        calc ({d, e, a} : Multiset ℤ) = ({e, d, a} : Multiset ℤ) :=
            Multiset.cons_swap d e {a}
        _ = ({e, a, d} : Multiset ℤ) := by rw [Multiset.pair_comm d a]
        _ = ({a, e, d} : Multiset ℤ) := Multiset.cons_swap e a {d}
        _ = ({a, d, e} : Multiset ℤ) := by rw [Multiset.pair_comm e d]
      have h2 : ({b, c} : Multiset ℤ) = {d, e} :=
        (Multiset.cons_inj_right a).mp h'
      rcases pair_split h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · rfl
    · rw [Multiset.pair_comm c b]
    · exact (Multiset.cons_swap b a {c}).symm
    · calc ({a, b, c} : Multiset ℤ) = ({b, a, c} : Multiset ℤ) :=
          Multiset.cons_swap a b {c}
      _ = ({b, c, a} : Multiset ℤ) := by rw [Multiset.pair_comm a c]
      _ = ({c, b, a} : Multiset ℤ) := Multiset.cons_swap b c {a}
      _ = ({c, a, b} : Multiset ℤ) := by rw [Multiset.pair_comm b a]
    · calc ({a, b, c} : Multiset ℤ) = ({b, a, c} : Multiset ℤ) :=
          Multiset.cons_swap a b {c}
      _ = ({b, c, a} : Multiset ℤ) := by rw [Multiset.pair_comm a c]
    · calc ({a, b, c} : Multiset ℤ) = ({b, a, c} : Multiset ℤ) :=
          Multiset.cons_swap a b {c}
      _ = ({b, c, a} : Multiset ℤ) := by rw [Multiset.pair_comm a c]
      _ = ({c, b, a} : Multiset ℤ) := Multiset.cons_swap b c {a}
/-- The multiset and permutation formulations of B₃ agree. -/
theorem isB3_iff_isB3Perm (A : Finset ℤ) : IsB3 A ↔ IsB3Perm A := by
  constructor
  · intro h a ha b hb c hc d hd e he f hf hsum
    exact multiset_triple_eq_iff_perm.mp (h a ha b hb c hc d hd e he f hf hsum)
  · intro h a ha b hb c hc d hd e he f hf hsum
    exact multiset_triple_eq_iff_perm.mpr (h a ha b hb c hc d hd e he f hf hsum)

/-- Permutation conclusion from the B₃ property. -/
theorem IsB3.perm {A : Finset ℤ} (hA : IsB3 A)
    {a b c d e f : ℤ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hd : d ∈ A) (he : e ∈ A) (hf : f ∈ A) (hsum : a + b + c = d + e + f) :
    (a = d ∧ b = e ∧ c = f) ∨ (a = d ∧ b = f ∧ c = e) ∨
    (a = e ∧ b = d ∧ c = f) ∨ (a = e ∧ b = f ∧ c = d) ∨
    (a = f ∧ b = d ∧ c = e) ∨ (a = f ∧ b = e ∧ c = d) :=
  (isB3_iff_isB3Perm A).mp hA a ha b hb c hc d hd e he f hf hsum

/-- Bridge: the ℕ-multiset B₃ hypothesis (as in the Arithmetica4 CLAIM
statement) gives `IsB3` for the cast image in ℤ. -/
theorem isB3_image_natCast {A : Finset ℕ}
    (h : ∀ m₁ m₂ : Multiset ℕ, m₁.card = 3 → m₂.card = 3 →
      (∀ x ∈ m₁, x ∈ A) → (∀ x ∈ m₂, x ∈ A) → m₁.sum = m₂.sum → m₁ = m₂) :
    IsB3 (A.image fun n : ℕ => (n : ℤ)) := by
  intro a ha b hb c hc d hd e he f hf hsum
  simp only [mem_image] at ha hb hc hd he hf
  obtain ⟨a', ha', rfl⟩ := ha
  obtain ⟨b', hb', rfl⟩ := hb
  obtain ⟨c', hc', rfl⟩ := hc
  obtain ⟨d', hd', rfl⟩ := hd
  obtain ⟨e', he', rfl⟩ := he
  obtain ⟨f', hf', rfl⟩ := hf
  have hsum' : a' + b' + c' = d' + e' + f' := by
    simp only [← Nat.cast_add] at hsum
    exact Nat.cast_injective hsum
  have hms := h {a', b', c'} {d', e', f'} (by simp) (by simp)
    (by simp [ha', hb', hc']) (by simp [hd', he', hf'])
    (by simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton]; omega)
  have := congrArg (Multiset.map fun n : ℕ => (n : ℤ)) hms
  simpa using this

/-- Casting a ℕ finset to ℤ preserves cardinality. -/
theorem card_image_natCast (A : Finset ℕ) :
    (A.image fun n : ℕ => (n : ℤ)).card = A.card :=
  card_image_of_injective A (fun m n h => by simpa using congrArg Int.toNat h)

/-- `r_{A-A}(x) = #{(a,c) ∈ A² : a - c = x}` — Green's `A ∗ A (x)`. -/
def diffCount (A : Finset ℤ) (x : ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 - p.2 = x).card

/-- `r_{A+A}(s) = #{(a,b) ∈ A² : a + b = s}`. -/
def pairSumCount (A : Finset ℤ) (s : ℤ) : ℕ :=
  ((A ×ˢ A).filter fun p => p.1 + p.2 = s).card

/-- `#{a+b+c = s}` (ordered triples). -/
def tripleSumCount (A : Finset ℤ) (s : ℤ) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.1 + p.2.1 + p.2.2 = s).card

/-- `#{a+b-c = x}` — Green's `A ∗ A ∗ A (x)`. -/
def tripleCount (A : Finset ℤ) (x : ℤ) : ℕ :=
  ((A ×ˢ A ×ˢ A).filter fun p => p.1 + p.2.1 - p.2.2 = x).card

/-- `#{a+b-c-d = x}` — Green's `A ∗ A ∗ A ∗ A (x)`. -/
def quadCount (A : Finset ℤ) (x : ℤ) : ℕ :=
  ((A ×ˢ A ×ˢ A ×ˢ A).filter fun p => p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = x).card

/-- Additive energy `#{a+b = c+d}` (ordered quadruples). -/
def energyCount (A : Finset ℤ) : ℕ :=
  ((A ×ˢ A ×ˢ A ×ˢ A).filter fun p => p.1 + p.2.1 = p.2.2.1 + p.2.2.2).card

/-- Green's intermediate bound: `A ∗ A ∗ A (x) ≤ 2 (1 + |A| · A(x))`. -/
theorem tripleCount_le {A : Finset ℤ} (hA : IsB3 A) (x : ℤ) :
    tripleCount A x ≤ 2 * (1 + A.card * (if x ∈ A then 1 else 0)) := by
  classical
  set S := (A ×ˢ A ×ˢ A).filter (fun p => p.1 + p.2.1 - p.2.2 = x) with hS
  set G := S.filter (fun p => p.2.2 ≠ p.1 ∧ p.2.2 ≠ p.2.1) with hG
  set D := S.filter (fun p => p.2.2 = p.1 ∨ p.2.2 = p.2.1) with hD
  have hcard : S.card ≤ G.card + D.card := by
    refine le_trans (card_le_card ?_) (card_union_le G D)
    intro p hp
    by_cases h : p.2.2 = p.1 ∨ p.2.2 = p.2.1
    · exact mem_union_right G (mem_filter.mpr ⟨hp, h⟩)
    · exact mem_union_left D (mem_filter.mpr ⟨hp,
        ⟨fun hh => h (Or.inl hh), fun hh => h (Or.inr hh)⟩⟩)
  have hG2 : G.card ≤ 2 := by
    rcases G.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
    · simp [h]
    · obtain ⟨a₀, b₀, c₀⟩ := p₀
      simp only [hG, hS, mem_filter, mem_product] at hp₀
      obtain ⟨⟨⟨ha₀, hb₀, hc₀⟩, heq₀⟩, hne₀⟩ := hp₀
      refine le_trans (card_le_card (t := {(a₀, b₀, c₀), (b₀, a₀, c₀)}) ?_) (by
        refine le_trans (card_insert_le _ _) ?_
        simp)
      intro p hp
      obtain ⟨a, b, c⟩ := p
      simp only [hG, hS, mem_filter, mem_product] at hp
      obtain ⟨⟨⟨ha, hb, hc⟩, heq⟩, hne⟩ := hp
      -- `a + b + c₀ = a₀ + b₀ + c`, so B₃ applies.
      have hperm := hA.perm ha hb hc₀ ha₀ hb₀ hc (by omega)
      simp only [mem_insert, mem_singleton, Prod.mk.injEq]
      rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact absurd h1.symm hne.2
      · exact Or.inr ⟨rfl, rfl, rfl⟩
      · exact absurd h1.symm hne.2
      · exact absurd h1.symm hne.1
      · exact absurd h1.symm hne.1
  have hD2 : D.card ≤ 2 * A.card * (if x ∈ A then 1 else 0) := by
    by_cases hx : x ∈ A
    · have hif : (if x ∈ A then 1 else 0) = 1 := by simp [hx]
      rw [hif, mul_one]
      -- Inject degenerate solutions into `A ×ˢ Bool`:
      -- `c = a` forces `b = x` (record `a`); else `c = b` forces `a = x`
      -- (record `b`).
      have hinj : D.card ≤ (A ×ˢ (univ : Finset Bool)).card := by
        refine card_le_card_of_injOn
          (fun p => if p.2.2 = p.1 then (p.1, false) else (p.2.1, true)) ?_ ?_
        · intro p hp
          obtain ⟨a, b, c⟩ := p
          simp only [mem_coe, hD, hS, mem_filter, mem_product] at hp
          obtain ⟨⟨⟨ha, hb, -⟩, -⟩, -⟩ := hp
          by_cases h : c = a <;> simp [h, ha, hb]
        · intro p hp q hq hfeq
          obtain ⟨a, b, c⟩ := p
          obtain ⟨a', b', c'⟩ := q
          simp only [mem_coe, hD, hS, mem_filter, mem_product] at hp hq
          obtain ⟨⟨⟨ha, hb, hc⟩, heq⟩, hdeg⟩ := hp
          obtain ⟨⟨⟨ha', hb', hc'⟩, heq'⟩, hdeg'⟩ := hq
          by_cases h1 : c = a <;> by_cases h2 : c' = a' <;>
            simp only [h1, h2, ite_true, ite_false, Prod.mk.injEq,
              Bool.false_eq_true, Bool.true_eq_false, and_false] at hfeq
          · obtain ⟨rfl, -⟩ := hfeq
            rcases hdeg with rfl | rfl <;> rcases hdeg' with rfl | rfl <;>
              simp_all
          · obtain ⟨rfl, -⟩ := hfeq
            rcases hdeg with rfl | rfl <;> rcases hdeg' with rfl | rfl <;>
              simp_all
      rw [card_product] at hinj
      simp at hinj
      omega
    · have hif : (if x ∈ A then 1 else 0) = 0 := by simp [hx]
      rw [hif, mul_zero]
      have : D = ∅ := by
        apply eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨a, b, c⟩ := p
        simp only [hD, hS, mem_filter, mem_product] at hp
        obtain ⟨⟨⟨ha, hb, hc⟩, heq⟩, hdeg⟩ := hp
        rcases hdeg with rfl | rfl
        · have hbx : b = x := by omega
          subst hbx
          exact hx hb
        · have hax : a = x := by omega
          subst hax
          exact hx ha
      simp [this]
  unfold tripleCount
  rw [← hS]
  have hmul : 2 * A.card * (if x ∈ A then 1 else 0)
      = 2 * (A.card * (if x ∈ A then 1 else 0)) := by ring
  omega

/-- `quadCount` fibres over the last coordinate: Green's identity
`A∗A∗A∗A(x) = Σ_y (A∗A∗A)(y) A(y-x)`, in integer form. -/
theorem quadCount_eq_sum_tripleCount (A : Finset ℤ) (x : ℤ) :
    quadCount A x = ∑ d ∈ A, tripleCount A (x + d) := by
  classical
  have hmaps : Set.MapsTo (fun p : ℤ × ℤ × ℤ × ℤ => p.2.2.2)
      ↑((A ×ˢ A ×ˢ A ×ˢ A).filter
        (fun p => p.1 + p.2.1 - p.2.2.1 - p.2.2.2 = x)) ↑A := by
    intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp
    exact hp.1.2.2.2
  unfold quadCount tripleCount
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun d hd => ?_
  refine card_nbij' (fun p => (p.1, p.2.1, p.2.2.1)) (fun p => (p.1, p.2.1, p.2.2, d))
    ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨⟨ha, hb, hc, -⟩, heq⟩, rfl⟩ := hp
    exact ⟨⟨ha, hb, hc⟩, by omega⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨ha, hb, hc⟩, heq⟩ := hp
    exact ⟨⟨⟨ha, hb, hc, hd⟩, by omega⟩, trivial⟩
  · intro p hp
    obtain ⟨a, b, c, d'⟩ := p
    simp only [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨⟨-, -, -, -⟩, -⟩, rfl⟩ := hp
    rfl
  · intro p _
    obtain ⟨a, b, c⟩ := p
    rfl

/-- `r_{A-A}(x)` counts `d ∈ A` with `x + d ∈ A`. -/
theorem diffCount_eq_filter (A : Finset ℤ) (x : ℤ) :
    diffCount A x = (A.filter fun d => x + d ∈ A).card := by
  classical
  unfold diffCount
  refine card_nbij' (fun p => p.2) (fun d => (x + d, d)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨ha, hb⟩, heq⟩ := hp
    refine ⟨hb, ?_⟩
    have h1 : x + p.2 = p.1 := by omega
    rwa [h1]
  · intro d hd
    simp only [mem_coe, mem_filter, mem_product] at hd ⊢
    obtain ⟨hdA, hxd⟩ := hd
    exact ⟨⟨hxd, hdA⟩, by ring⟩
  · intro p hp
    obtain ⟨a, b⟩ := p
    simp only [mem_coe, mem_filter, mem_product] at hp
    obtain ⟨⟨-, -⟩, heq⟩ := hp
    have heq' : a - b = x := heq
    show (x + b, b) = (a, b)
    exact Prod.ext (by omega) rfl
  · intro d _
    rfl

/-- **Green Lemma 16** (Acta Arith. 100 (2001), §6):
`A ∗ A ∗ A ∗ A (x) ≤ 2|A| (1 + (A ∗ A)(x))` for a B₃ set `A ⊆ ℤ`,
i.e. `#{a+b-c-d = x} ≤ 2|A| (1 + #{a-c = x})`. -/
theorem green_lemma16 {A : Finset ℤ} (hA : IsB3 A) (x : ℤ) :
    quadCount A x ≤ 2 * A.card * (1 + diffCount A x) := by
  classical
  rw [quadCount_eq_sum_tripleCount]
  refine le_trans (Finset.sum_le_sum fun d _ => tripleCount_le hA (x + d)) ?_
  have hind : (∑ d ∈ A, (if x + d ∈ A then 1 else 0)) = diffCount A x := by
    rw [diffCount_eq_filter]
    exact Finset.sum_boole (fun d => x + d ∈ A) A
  have hterm : ∀ d : ℤ, 2 * (1 + A.card * (if x + d ∈ A then 1 else 0))
      = 2 + (2 * A.card) * (if x + d ∈ A then 1 else 0) := fun d => by ring
  rw [sum_congr rfl (fun d _ => hterm d), sum_add_distrib, sum_const,
    ← Finset.mul_sum, hind]
  simp only [Nat.nsmul_eq_mul]
  have hmul : 2 * A.card * (1 + diffCount A x)
      = A.card * 2 + 2 * A.card * diffCount A x := by ring
  omega

/-- Each triple sum has at most 6 ordered representations in a B₃ set. -/
theorem tripleSumCount_le_six {A : Finset ℤ} (hA : IsB3 A) (s : ℤ) :
    tripleSumCount A s ≤ 6 := by
  classical
  set S := (A ×ˢ A ×ˢ A).filter (fun p => p.1 + p.2.1 + p.2.2 = s) with hS
  rcases S.eq_empty_or_nonempty with h | ⟨p₀, hp₀⟩
  · unfold tripleSumCount
    simp [← hS, h]
  · obtain ⟨a₀, b₀, c₀⟩ := p₀
    simp only [hS, mem_filter, mem_product] at hp₀
    obtain ⟨⟨ha₀, hb₀, hc₀⟩, heq₀⟩ := hp₀
    unfold tripleSumCount
    rw [← hS]
    refine le_trans (card_le_card (t := {(a₀, b₀, c₀), (a₀, c₀, b₀), (b₀, a₀, c₀),
      (b₀, c₀, a₀), (c₀, a₀, b₀), (c₀, b₀, a₀)}) ?_) (by
      refine le_trans (card_insert_le _ _) ?_
      refine le_trans (Nat.add_le_add_right (card_insert_le _ _) _) ?_
      refine le_trans (Nat.add_le_add_right
        (Nat.add_le_add_right (card_insert_le _ _) _) _) ?_
      refine le_trans (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _) _) ?_
      refine le_trans (Nat.add_le_add_right
        (Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (card_insert_le _ _) _) _) _) _) ?_
      simp)
    intro p hp
    obtain ⟨a, b, c⟩ := p
    simp only [hS, mem_filter, mem_product] at hp
    obtain ⟨⟨ha, hb, hc⟩, heq⟩ := hp
    have hperm := hA.perm ha hb hc ha₀ hb₀ hc₀ (by omega)
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    rcases hperm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))))

/-- Trivial counting bound: `A ⊆ [1,N]` B₃ implies `|A|³ ≤ 18N`
(Green's trivial bound (2) for `h=3, g=1` is `(18)^{1/3} N^{1/3}`). -/
theorem card_cube_le {A : Finset ℤ} {N : ℕ} (hA : IsB3 A)
    (hsub : A ⊆ Finset.Icc 1 (N : ℤ)) : A.card ^ 3 ≤ 18 * N := by
  classical
  have htriples : (A ×ˢ A ×ˢ A).card = A.card ^ 3 := by
    rw [card_product, card_product]; ring
  have hfiber : (A ×ˢ A ×ˢ A).card
      = ∑ s ∈ Finset.Icc 3 (3 * (N : ℤ)), tripleSumCount A s := by
    unfold tripleSumCount
    refine card_eq_sum_card_fiberwise
      (s := A ×ˢ A ×ˢ A) (t := Finset.Icc 3 (3 * (N : ℤ)))
      (f := fun p : ℤ × ℤ × ℤ => p.1 + p.2.1 + p.2.2) ?_
    intro p hp
    obtain ⟨a, b, c⟩ := p
    simp only [mem_product, mem_coe] at hp
    obtain ⟨ha, hb, hc⟩ := hp
    have ha' := Finset.mem_Icc.mp (hsub ha)
    have hb' := Finset.mem_Icc.mp (hsub hb)
    have hc' := Finset.mem_Icc.mp (hsub hc)
    simp only [mem_coe, Finset.mem_Icc]
    omega
  have hsum : (∑ s ∈ Finset.Icc 3 (3 * (N : ℤ)), tripleSumCount A s)
      ≤ 6 * (Finset.Icc 3 (3 * (N : ℤ))).card := by
    refine le_trans (Finset.sum_le_sum fun s _ => tripleSumCount_le_six hA s) ?_
    rw [sum_const]
    simp [mul_comm]
  have hIcc : (Finset.Icc 3 (3 * (N : ℤ))).card ≤ 3 * N := by
    rw [Int.card_Icc]
    omega
  omega

/-- General fibre-square identity: `Σ_y #{p : f p = y}² = #{(p,q) : f p = f q}`. -/
theorem sum_sq_fiber (S : Finset (ℤ × ℤ)) (f : ℤ × ℤ → ℤ) :
    (∑ y ∈ S.image f, ((S.filter fun p => f p = y).card) ^ 2)
      = ((S ×ˢ S).filter fun pq => f pq.1 = f pq.2).card := by
  classical
  have hmaps : Set.MapsTo (fun pq : (ℤ × ℤ) × (ℤ × ℤ) => f pq.1)
      ↑((S ×ˢ S).filter (fun pq => f pq.1 = f pq.2)) ↑(S.image f) := by
    intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq
    exact mem_image_of_mem f hpq.1.1
  rw [card_eq_sum_card_fiberwise hmaps]
  refine sum_congr rfl fun y _ => ?_
  have hsq : ((S.filter fun p => f p = y).card) ^ 2
      = ((S.filter fun p => f p = y) ×ˢ (S.filter fun p => f p = y)).card := by
    rw [card_product]; ring
  rw [hsq]
  refine card_nbij' id id ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
    obtain ⟨⟨hp, hy'⟩, ⟨hq, hy''⟩⟩ := hpq
    exact ⟨⟨⟨hp, hq⟩, by omega⟩, hy'⟩
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product, id_eq] at hpq ⊢
    obtain ⟨⟨⟨hp, hq⟩, heq⟩, hy'⟩ := hpq
    exact ⟨⟨hp, hy'⟩, ⟨hq, by omega⟩⟩
  · intro pq _
    rfl
  · intro pq _
    rfl

/-- Energy identity, sum form: `Σ_s r_{A+A}(s)² = #{a+b=c+d}`. -/
theorem sum_pairSumCount_sq (A : Finset ℤ) :
    (∑ s ∈ (A ×ˢ A).image (fun p => p.1 + p.2), (pairSumCount A s) ^ 2)
      = energyCount A := by
  classical
  unfold pairSumCount energyCount
  rw [sum_sq_fiber]
  refine card_nbij' (fun pq => (pq.1.1, pq.1.2, pq.2.1, pq.2.2))
    (fun p => ((p.1, p.2.1), (p.2.2.1, p.2.2.2))) ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq ⊢
    obtain ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩ := hpq
    exact ⟨⟨ha, hb, hc, hd⟩, heq⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, heq⟩
  · intro pq _
    obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := pq
    rfl
  · intro p _
    obtain ⟨a, b, c, d⟩ := p
    rfl

/-- Energy identity, difference form: `Σ_x r_{A-A}(x)² = #{a+b=c+d}`
(the `M(f)` quantity of Green §1 for `f = 1_A`, up to his normalisation). -/
theorem sum_diffCount_sq (A : Finset ℤ) :
    (∑ x ∈ (A ×ˢ A).image (fun p => p.1 - p.2), (diffCount A x) ^ 2)
      = energyCount A := by
  classical
  unfold diffCount energyCount
  rw [sum_sq_fiber]
  -- `((a,c),(a',c'))` with `a-c = a'-c'` maps to `(a,c',a',c)`.
  refine card_nbij' (fun pq => (pq.1.1, pq.2.2, pq.2.1, pq.1.2))
    (fun p => ((p.1, p.2.2.2), (p.2.2.1, p.2.1))) ?_ ?_ ?_ ?_
  · intro pq hpq
    simp only [mem_coe, mem_filter, mem_product] at hpq ⊢
    obtain ⟨⟨⟨ha, hc⟩, ⟨ha', hc'⟩⟩, heq⟩ := hpq
    exact ⟨⟨ha, hc', ha', hc⟩, by omega⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product] at hp ⊢
    obtain ⟨⟨ha, hb, hc, hd⟩, heq⟩ := hp
    exact ⟨⟨⟨ha, hd⟩, ⟨hc, hb⟩⟩, by omega⟩
  · intro pq _
    obtain ⟨⟨a, c⟩, ⟨a', c'⟩⟩ := pq
    rfl
  · intro p _
    obtain ⟨a, b, c, d⟩ := p
    rfl

end GreenB3

#print axioms GreenB3.multiset_triple_eq_iff_perm
#print axioms GreenB3.isB3_image_natCast
#print axioms GreenB3.tripleCount_le
#print axioms GreenB3.green_lemma16
#print axioms GreenB3.card_cube_le
#print axioms GreenB3.sum_diffCount_sq
#print axioms GreenB3.sum_pairSumCount_sq
