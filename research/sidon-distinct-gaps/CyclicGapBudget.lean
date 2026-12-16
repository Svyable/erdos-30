import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite gap-budget inequality. This theorem assumes only that the positive
cyclic gaps are distinct: it does not assume the existence of Bose-Chowla
sets or assert Erdős #30.

A cyclic Sidon set's clockwise adjacent gaps are distinct: equal nonzero
oriented differences would repeat an ordered pair in its difference set.

For k distinct positive gaps bounded by M:
  2 * sum gaps + k*(k+1) <= 2*k*(M+1).
At sum gaps=p²-1 and k=p>=3, it follows that 2*M >= 3*p-1.
-/

namespace CyclicGapBudget

private theorem lower_sum_of_positive (D : Finset ℕ)
    (hpos : ∀ d ∈ D, 1 ≤ d) :
    D.card * (D.card + 1) ≤ 2 * ∑ d ∈ D, d := by
  let e : Fin D.card ↪o ℕ := D.orderEmbOfFin rfl
  have hge : ∀ i : Fin D.card, i.1 + 1 ≤ e i := by
    intro i
    rcases i with ⟨idx, hlt⟩
    induction idx with
    | zero =>
      exact hpos (e ⟨0, hlt⟩) (Finset.orderEmbOfFin_mem D rfl ⟨0, hlt⟩)
    | succ j ih =>
      have h1 : j + 1 ≤ e ⟨j, by omega⟩ := ih (by omega)
      have h2 : e ⟨j, by omega⟩ < e ⟨j + 1, hlt⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
      change j + 1 + 1 ≤ e ⟨j + 1, hlt⟩
      omega
  have hsum_eq : ∑ i : Fin D.card, e i = ∑ d ∈ D, d := by
    refine Finset.sum_bij (fun i _ => e i)
      (fun i _ => Finset.orderEmbOfFin_mem D rfl i)
      (fun _ _ _ _ h => e.injective h)
      (fun d hd => ?_)
      (fun _ _ => rfl)
    have hmem : d ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hd
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hsum_fin :
      ∑ i : Fin D.card, (i.1 + 1) =
        ∑ j ∈ Finset.range D.card, (j + 1) :=
    Fin.sum_univ_eq_sum_range (fun j => j + 1) D.card
  have hle : ∑ i : Fin D.card, (i.1 + 1) ≤ ∑ i : Fin D.card, e i :=
    Finset.sum_le_sum fun i _ => hge i
  rw [hsum_fin, hsum_eq] at hle
  have htri : 2 * ∑ j ∈ Finset.range D.card, (j + 1) =
      D.card * (D.card + 1) := by
    induction D.card with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      nlinarith
  nlinarith

/-- Sharp complementary-sum budget for a finite set of distinct positive gaps. -/
theorem distinct_gap_budget (D : Finset ℕ) (M : ℕ)
    (_hpos : ∀ d ∈ D, 1 ≤ d) (hle : ∀ d ∈ D, d ≤ M) :
    2 * (∑ d ∈ D, d) + D.card * (D.card + 1) ≤
      2 * D.card * (M + 1) := by
  let F : Finset ℕ := D.image (fun d => M + 1 - d)
  have hinj : Set.InjOn (fun d : ℕ => M + 1 - d) (D : Set ℕ) := by
    intro a ha b hb hab
    have haM := hle a ha
    have hbM := hle b hb
    change M + 1 - a = M + 1 - b at hab
    omega
  have hFcard : F.card = D.card := Finset.card_image_of_injOn hinj
  have hFpos : ∀ d ∈ F, 1 ≤ d := by
    intro d hd
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have := hle a ha
    omega
  have hsum_img : (∑ d ∈ F, d) = ∑ a ∈ D, (M + 1 - a) :=
    Finset.sum_image hinj
  have hbalance :
      (∑ a ∈ D, (M + 1 - a)) + (∑ a ∈ D, a) =
        D.card * (M + 1) := by
    rw [← Finset.sum_add_distrib]
    calc
      ∑ a ∈ D, (M + 1 - a + a) = ∑ _a ∈ D, (M + 1) := by
        apply Finset.sum_congr rfl
        intro a ha
        exact Nat.sub_add_cancel (by have := hle a ha; omega)
      _ = D.card * (M + 1) := by simp
  have hlower := lower_sum_of_positive F hFpos
  rw [hFcard, hsum_img] at hlower
  nlinarith

/-- At p distinct positive gaps with total length p²-1,
the largest gap must be at least (3p-1)/2 for p>=3. -/
theorem max_gap_two_mul_ge (D : Finset ℕ) (p M : ℕ)
    (hp : 3 ≤ p) (hcard : D.card = p)
    (hsum : ∑ d ∈ D, d = p ^ 2 - 1)
    (hpos : ∀ d ∈ D, 1 ≤ d) (hle : ∀ d ∈ D, d ≤ M) :
    3 * p - 1 ≤ 2 * M := by
  have hcore := distinct_gap_budget D M hpos hle
  rw [hcard, hsum] at hcore
  have hp2 : 1 ≤ p ^ 2 := by nlinarith
  have hp_sq_sub : p ^ 2 - 1 + 1 = p ^ 2 :=
    Nat.sub_add_cancel hp2
  by_contra hbad
  have hM : 2 * (M + 1) ≤ 3 * p := by omega
  have hbound := Nat.mul_le_mul_left p hM
  nlinarith

#print axioms CyclicGapBudget.distinct_gap_budget
#print axioms CyclicGapBudget.max_gap_two_mul_ge

end CyclicGapBudget
