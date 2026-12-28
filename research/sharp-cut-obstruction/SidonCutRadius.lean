import Mathlib

namespace SidonCutRadius

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Split all oriented pairs recording a change of cut side. Each unoriented
crossed pair appears twice. The orientation-free count is half this. -/
def changedPairs (S : Finset α) : Finset (α × α) :=
  univ.filter (fun p => (p.1 ∈ S ∧ p.2 ∉ S) ∨ (p.1 ∉ S ∧ p.2 ∈ S))

theorem changedPairs_card (S : Finset α) :
    (changedPairs S).card = 2 * S.card * (Fintype.card α - S.card) := by
  classical
  have hpartition : changedPairs S = (S ×ˢ (univ \ S)) ∪ ((univ \ S) ×ˢ S) := by
    ext p
    simp [changedPairs, mem_product]
  have hd : Disjoint (S ×ˢ (univ \ S)) ((univ \ S) ×ˢ S) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (Finset.mem_sdiff.mp (Finset.mem_product.mp hq).1).2
      (Finset.mem_product.mp hp).1
  rw [hpartition, card_union_of_disjoint hd, card_product, card_product,
    card_sdiff, inter_eq_left.mpr (subset_univ S), card_univ]
  ring

/-- Transport the changed pairs along the injective nonzero circular-difference
map. The unchanged statement holds for any concrete labelling of the gaps. -/
theorem gap_changes_card {β : Type*} [DecidableEq β]
    (S : Finset α) (gap : α × α → β)
    (hs : (↑(changedPairs S) : Set (α × α)).InjOn gap) :
    ((changedPairs S).image gap).card =
      2 * S.card * (Fintype.card α - S.card) := by
  rw [card_image_of_injOn hs, changedPairs_card]

/-- For a cut advance, a pair changes orientation exactly when its two
endpoints differ on membership in the traversed arc. -/
theorem change_iff_cross {a b c d : Bool} :
    ((a ^^ b) != ((a ^^ c) ^^ (b ^^ d))) = (c ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- A universal averaging certificate for the upper side of a cut covering
radius; its parity refinement handles the even case with integral mean. -/
theorem of_sum_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℕ) (R : ℕ) (h : ∑ i, d i ≤ Fintype.card ι * R) :
    ∃ i, d i ≤ R := by
  classical
  by_contra! hn
  have h' : Fintype.card ι * (R+1) ≤ ∑ i, d i := by
    simpa [Nat.mul_comm] using
      (Finset.sum_le_sum (s := (univ : Finset ι))
        (fun i _ => show R+1 ≤ d i from hn i))
  have hp : 0 < Fintype.card ι := Fintype.card_pos
  rw [Nat.mul_add, Nat.mul_one] at h'
  omega

theorem of_sum_bound_with_parity {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℕ) (R : ℕ) (h : ∑ i, d i ≤ Fintype.card ι * R)
    (hpar : ∃ i j, d i % 2 ≠ d j % 2) :
    ∃ i, d i < R := by
  classical
  by_contra! hn
  obtain ⟨i,j,hij⟩ := hpar
  have hi : R < d i ∨ R < d j := by
    have hi' := hn i
    have hj' := hn j
    by_contra! he
    exact hij (congrArg (fun n : ℕ => n % 2) (show d i = d j by omega))
  have hup (k : ι) (hk : R < d k) : Fintype.card ι * R < ∑ i, d i := by
    have ha : (∑ _i : ι, R) < ∑ i, d i :=
      Finset.sum_lt_sum (fun i _ => hn i) ⟨k, Finset.mem_univ k, hk⟩
    simpa [Nat.mul_comm] using ha
  exact hi.elim (fun hi => (not_lt_of_ge h) (hup i hi))
    (fun hj => (not_lt_of_ge h) (hup j hj))

variable {ι ε : Type*} [Fintype ι] [Nonempty ι] [Fintype ε]

/-- A target chooses one bit on each unordered complementary-gap coordinate. -/
def targetDistance (mask : ι → ε → Bool) (target : ε → Bool) (i : ι) : ℕ :=
  ∑ e, if mask i e = target e then 0 else 1

def majoritySum (mask : ι → ε → Bool) : ℕ :=
  ∑ e, max (∑ i, if mask i e = true then 0 else 1)
           (∑ i, if mask i e = false then 0 else 1)

omit [Nonempty ι] in
theorem distance_total_le (mask : ι → ε → Bool) (target : ε → Bool) :
    ∑ i, targetDistance mask target i ≤ majoritySum mask := by
  classical
  unfold targetDistance majoritySum
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases ht : target e
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Exact top-level certificate for a finite code radius: a sharp witness plus
the coordinate-majority bound, with the correction when distance parity varies
and the maximum mean is an integer. -/
theorem covering_certificate (mask : ι → ε → Bool) (R : ℕ)
    (hmajor : majoritySum mask ≤ Fintype.card ι * (R+1))
    (hcorrect : majoritySum mask ≤ Fintype.card ι * R ∨
      ∀ target, ∃ i j, targetDistance mask target i % 2 ≠ targetDistance mask target j % 2)
    (hsharp : ∃ target, ∀ i, R ≤ targetDistance mask target i) :
    (∀ target, ∃ i, targetDistance mask target i ≤ R) ∧
      ∃ target, ∀ i, R ≤ targetDistance mask target i := by
  refine ⟨?_, hsharp⟩
  intro target
  rcases hcorrect with h | h
  · exact of_sum_bound _ R ((distance_total_le mask target).trans h)
  · obtain ⟨i, hi⟩ := of_sum_bound_with_parity _ (R+1)
      ((distance_total_le mask target).trans hmajor) (h target)
    exact ⟨i, by omega⟩

/-- Distances from an alternating orientation of even-code antipodal
coordinates. The second half complements the first half. -/
def antipodalTrace (q i : ℕ) : ℕ :=
  if i < q then q/2 + i%2 else q - (q/2 + (i-q)%2)

theorem antipodalTrace_complement (q i : ℕ) (hi : i < q) :
    antipodalTrace q i + antipodalTrace q (i+q) = q := by
  simp only [antipodalTrace, if_pos hi, if_neg (show ¬ i+q < q by omega),
    Nat.add_sub_cancel]
  omega

theorem antipodalTrace_minimum (q : ℕ) (hq : 0 < q) :
    (∀ i < 2*q, q/2 - (if q%2 = 0 then 1 else 0) ≤ antipodalTrace q i) ∧
    ∃ i < 2*q, antipodalTrace q i = q/2 - (if q%2 = 0 then 1 else 0) := by
  constructor
  · intro i _
    unfold antipodalTrace
    split <;> split <;> omega
  · by_cases h : q%2 = 0
    · have hex : q+1 < 2*q := by omega
      refine ⟨q+1,hex,?_⟩
      simp only [antipodalTrace, if_neg (show ¬ q+1 < q by omega), if_pos h,
        show q+1-q = 1 by omega]
      omega
    · exact ⟨0, by omega, by simp [antipodalTrace,hq,h]⟩

end SidonCutRadius

#print axioms SidonCutRadius.changedPairs_card
#print axioms SidonCutRadius.change_iff_cross
#print axioms SidonCutRadius.of_sum_bound
#print axioms SidonCutRadius.of_sum_bound_with_parity

#print axioms SidonCutRadius.gap_changes_card

#print axioms SidonCutRadius.distance_total_le
#print axioms SidonCutRadius.covering_certificate

#print axioms SidonCutRadius.antipodalTrace_complement
#print axioms SidonCutRadius.antipodalTrace_minimum
