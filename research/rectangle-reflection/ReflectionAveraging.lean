import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Lean

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000

namespace SidonReflectionAveraging

def raw (u q : Int) : Int := max 0 (u-max 0 q)

def nestedLoss (t q : Int) : Int := max 0 (min q (t-q))

/-- A reflected pair pays two costs. Only the nested geometry can lose from
the full single-lag charge, and its loss is at most the smaller end gap. -/
theorem two_sided_budget (u t q : Int) (hu : 0≤u) (ht : 0≤t) :
    u - nestedLoss t q ≤ raw u q + raw u (t-q) := by
  simp only [raw,nestedLoss]
  omega

/-- The numerical minimum over an unrestricted separation. -/
theorem uniform_two_sided (u t q : Int) (hu : 0≤u) (ht : 0≤t) :
    max 0 (min u (2*u-t)) ≤ raw u q + raw u (t-q) := by
  simp only [raw]
  omega

theorem no_loss_outside (u t q : Int) (hu : 0≤u) (ht : 0≤t)
    (h : q≤0 ∨ t≤q) : u ≤ raw u q + raw u (t-q) := by
  simp only [raw]
  omega

theorem nested_loss_sharp (t q : Int) (hq : 0≤q) (ht : q≤t) :
    let u := max q (t-q)
    u - (raw u q + raw u (t-q)) = nestedLoss t q := by
  simp only [raw,nestedLoss]
  omega

/-- On a paired-lag row, the two orientations use separations q and t−q.
The coordinates a,b are the actual lower owners of h,h+t; reflection in
N reverses the upper and lower endpoints. -/
theorem reflected_owner (N a b h t : Int) :
    (N-(b+h+t)) - (N-(a+h)) + t = a-b := by omega

/-- At most two query lags can be lost per missing lag: the lag itself
and the lag shifted back by t. No random or residue hypothesis is used. -/
theorem available_pair_count (H D : Finset Nat) (t : Nat) :
    let M := (H ∪ H.image (fun h => h+t)) \ D
    let P := H.filter (fun h => h∈D ∧ h+t∈D)
    H.card ≤ P.card+2*M.card := by
  classical
  let M := (H ∪ H.image (fun h => h+t)) \ D
  let X := H.filter (·∉D)
  let Y := H.filter (fun h => h+t∉D)
  let P := H.filter (fun h => h∈D ∧ h+t∈D)
  have hx : X ⊆ M := by
    intro h hh
    obtain ⟨hh,hn⟩ := Finset.mem_filter.mp hh
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hh,hn⟩
  have hy : Y.image (fun h => h+t) ⊆ M := by
    intro h hh
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi),hn⟩
  have hc : (Y.image (fun h => h+t)).card=Y.card :=
    Finset.card_image_of_injective _ (by intro a b hab; exact Nat.add_right_cancel hab)
  have hcov : H ⊆ P ∪ (X ∪ Y) := by
    intro h hh
    by_cases h₁ : h∈D
    · by_cases h₂ : h+t∈D
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh,h₁,h₂⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hh,h₂⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hh,h₁⟩))
  have h₁ := Finset.card_le_card hx
  have h₂ := Finset.card_le_card hy
  have h₃ := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h₄ := Finset.card_union_le X Y
  change H.card ≤ P.card+2*M.card
  omega

/-- On the same pool, a bounded nonnegative charge loses at most its
maximum times the number of excluded query lags. -/
theorem weighted_available (H D : Finset Nat) (t B : Nat) (w : Nat → Nat)
    (hw : ∀ h∈H, w h≤B) :
    let M := (H ∪ H.image (fun h => h+t)) \ D
    let P := H.filter (fun h => h∈D ∧ h+t∈D)
    ∑ h ∈ H, w h ≤ (∑ h ∈ P, w h) + B*(2*M.card) := by
  classical
  let M := (H ∪ H.image (fun h => h+t)) \ D
  let P := H.filter (fun h => h∈D ∧ h+t∈D)
  have hPH : P ⊆ H := Finset.filter_subset _ _
  have hcard := Finset.card_sdiff_add_card_eq_card hPH
  have htwo := available_pair_count H D t
  change H.card ≤ P.card+2*M.card at htwo
  have hc : (H \ P).card≤2*M.card := by omega
  have hb : ∑ h ∈ H \ P, w h ≤ B*(H \ P).card := by
    calc
      _ ≤ ∑ _h ∈ H \ P, B := Finset.sum_le_sum fun h hh => hw _ (Finset.mem_sdiff.mp hh).1
      _ = _ := by simp [Nat.mul_comm]
  have hg := Finset.sum_sdiff (f := w) hPH
  change ∑ h ∈ H, w h ≤ (∑ h ∈ P, w h) + B*(2*M.card)
  have he := Nat.mul_le_mul_left B hc
  omega


/-- An explicit full charge budget for paired lags in both orientations.
Only the missing query lags and actual nested-row prices are subtracted. -/
theorem aggregate_two_sided (H D : Finset Nat) (t L B : Nat) (q : Nat → Int)
    (hw : ∀ h∈H, h-L≤B) :
    let M := (H ∪ H.image (fun h => h+t)) \ D
    let P := H.filter (fun h => h∈D ∧ h+t∈D)
    (∑ h ∈ H, ((h-L : Nat) : Int)) ≤
      (∑ h ∈ P, (raw ((h-L : Nat) : Int) (q h) + raw ((h-L : Nat) : Int) (t-q h))) +
      (∑ h ∈ P, nestedLoss t (q h)) + ((B*(2*M.card) : Nat) : Int) := by
  classical
  let M := (H ∪ H.image (fun h => h+t)) \ D
  let P := H.filter (fun h => h∈D ∧ h+t∈D)
  have hw' := weighted_available H D t B (fun h => h-L) hw
  change (∑ h ∈ H, (h-L)) ≤ (∑ h ∈ P, (h-L)) + B*(2*M.card) at hw'
  have hh : (∑ h ∈ H, ((h-L : Nat) : Int)) ≤
      (∑ h ∈ P, ((h-L : Nat) : Int)) + ((B*(2*M.card) : Nat) : Int) := by
    rw [← Nat.cast_sum,← Nat.cast_sum]
    exact_mod_cast hw'
  have hs : (∑ h ∈ P, ((h-L : Nat) : Int)) ≤
      ∑ h ∈ P, (raw ((h-L : Nat) : Int) (q h) +
        raw ((h-L : Nat) : Int) (t-q h) + nestedLoss t (q h)) := by
    apply Finset.sum_le_sum
    intro h _
    have h' := two_sided_budget ((h-L : Nat) : Int) t (q h) (by omega) (by omega)
    omega
  rw [Finset.sum_add_distrib] at hs
  change (∑ h ∈ H, ((h-L : Nat) : Int)) ≤
    (∑ h ∈ P, (raw ((h-L : Nat) : Int) (q h) + raw ((h-L : Nat) : Int) (t-q h))) +
    (∑ h ∈ P, nestedLoss t (q h)) + ((B*(2*M.card) : Nat) : Int)
  omega


/-- The original and reflected holes cannot both be in a fixed right strip
when the two cutoffs are too small. This is an exact localization obstruction. -/
theorem no_common_top (N W b h t : Int) (hwide : 2*W+t-h<N) :
    ¬ (N-W≤b+t ∧ N-W≤N-b-h) := by omega

/-- Exits and returns under a finite involution balance exactly. This moves
a missing-short-window row into a transverse lag, not into a free deletion. -/
theorem finite_exit_balance {α : Type} [DecidableEq α] (U S : Finset α)
    (f : α → α) (hf : ∀ a∈U, f a∈U ∧ f (f a)=a) :
    (U.filter (fun a => a∈S ∧ f a∉S)).card =
    (U.filter (fun a => a∉S ∧ f a∈S)).card := by
  apply Finset.card_bij (fun a _ => f a)
  · intro a ha
    obtain ⟨ha,hs,ht⟩ := Finset.mem_filter.mp ha
    have h := hf a ha
    exact Finset.mem_filter.mpr ⟨h.1,ht,by simpa [h.2] using hs⟩
  · intro a ha b hb he
    have h₁ := (hf a (Finset.mem_filter.mp ha).1).2
    have h₂ := (hf b (Finset.mem_filter.mp hb).1).2
    exact h₁.symm.trans ((congrArg f he).trans h₂)
  · intro b hb
    obtain ⟨hb,hs,ht⟩ := Finset.mem_filter.mp hb
    have h := hf b hb
    exact ⟨f b,Finset.mem_filter.mpr ⟨h.1,ht,by simpa [h.2] using hs⟩,h.2⟩

end SidonReflectionAveraging

#print axioms SidonReflectionAveraging.two_sided_budget
#print axioms SidonReflectionAveraging.uniform_two_sided
#print axioms SidonReflectionAveraging.no_loss_outside
#print axioms SidonReflectionAveraging.nested_loss_sharp
#print axioms SidonReflectionAveraging.reflected_owner
#print axioms SidonReflectionAveraging.available_pair_count
#print axioms SidonReflectionAveraging.weighted_available

#print axioms SidonReflectionAveraging.aggregate_two_sided

#print axioms SidonReflectionAveraging.no_common_top
#print axioms SidonReflectionAveraging.finite_exit_balance
