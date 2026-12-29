import SidonUpperBound
import Coefficient
import Mathlib.Tactic

/-!
# Actual-set improvement under a measurable finite deficit

The renewal identities are generated in the pinned donor checkout.
No unconditional lower bound for the missing distances is assumed here.
-/
namespace RenewalDeficitPort
open SidonUpperBound
open MeasureTheory Set
open scoped BigOperators

def earlyMissing (A : Finset ℕ) (M : ℕ) : Finset ℕ :=
  missingShort A M ∩ Finset.Icc 1 (M/2)

theorem kernel_half_lower {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1/2) :
    (5/12 : ℝ) ≤ kernelG u := by
  rw [kernelG, abs_of_nonneg h0, ite_eq_left (by linarith : u ≤ 1)]
  have hs : u^2 ≤ 1/4 := by
    have hh := mul_le_mul h1 h1 h0 (by norm_num : 0 ≤ (1/2 : ℝ))
    nlinarith only [hh]
  have hp := mul_nonneg (show 0 ≤ 1/2-u by linarith)
    (show 0 ≤ 11/4-u/2-u^2 by linarith)
  nlinarith only [hp]

theorem early_missing_weight (A : Finset ℕ) {M : ℕ} (hM : 0 < M) :
    (5/12 : ℝ) * ((earlyMissing A M).card : ℝ) ≤ missingWeight A M := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  unfold missingWeight
  calc
    (5/12 : ℝ) * ((earlyMissing A M).card : ℝ) =
        ∑ _d ∈ earlyMissing A M, (5/12 : ℝ) := by simp [mul_comm]
    _ ≤ ∑ d ∈ earlyMissing A M, kernelG ((d : ℝ)/(M : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hd' := (Finset.mem_Icc.mp (Finset.mem_inter.mp hd).2).2
      have hd2 : 2*d ≤ M := by omega
      have hd2R : 2*(d : ℝ) ≤ (M : ℝ) := by exact_mod_cast hd2
      apply kernel_half_lower (by positivity)
      apply (div_le_iff₀ hMr).2
      linarith
    _ ≤ ∑ d ∈ missingShort A M, kernelG ((d : ℝ)/(M : ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      intro i _ _
      exact kernelG_nonneg _

theorem innerNu_self_nonneg {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ → ℝ) :
    0 ≤ innerNu T f f := by
  unfold innerNu
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro r hr
  apply mul_nonneg (by linarith [hr.1])
  apply intervalIntegral.integral_nonneg hT
  intro x _
  exact mul_self_nonneg _

theorem sidon_weighted_094 {N : ℕ} (hN : 10^7 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ))
    (hmany : let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
             let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3/4 : ℝ))
             q^2/100 ≤ ((earlyMissing A M).card : ℝ)) :
    (A.card : ℝ) ≤ Real.sqrt (N : ℝ) +
      (47/50 : ℝ) * (N : ℝ) ^ (4⁻¹ : ℝ) + 3 := by
  let q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
  let M : ℕ := Nat.floor (Real.sqrt 2 * (N : ℝ) ^ (3/4 : ℝ))
  let T : ℝ := (N : ℝ)-1+(M : ℝ)
  let R : ℝ := T/(M : ℝ)
  let P : ℝ := innerNu T (sidonW (M : ℝ) T) (sidonW (M : ℝ) T)
  let Q : ℝ := innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ))
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  obtain ⟨hqpos,hq2,hq3,hq4⟩ := fourth_root_pows hNpos
  change 0 < q at hqpos
  change q^2 = Real.sqrt (N : ℝ) at hq2
  change q^4 = (N : ℝ) at hq4
  have hq56 : (56.2 : ℝ) ≤ q := fourth_root_ge hN
  obtain ⟨hMl0,hMhi0,hMfloor,_,_,hR4⟩ := scale_bounds hN
  change (1.4 : ℝ)*q^3 < (M : ℝ) at hMl0
  change (M : ℝ) ≤ Real.sqrt 2*q^3 at hMhi0
  change Real.sqrt 2*q^3-1 < (M : ℝ) at hMfloor
  change 4 ≤ R at hR4
  have hMposR : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hMl0
  have hMpos : 0 < M := by exact_mod_cast hMposR
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlo : (141421/100000 : ℝ) ≤ Real.sqrt 2 := by
    by_contra! hh
    have hprod := mul_lt_mul_of_pos_right hh
      (show 0 < Real.sqrt 2+(141421/100000 : ℝ) by positivity)
    nlinarith only [hprod,hs2]
  have hhi : Real.sqrt 2 ≤ (14143/10000 : ℝ) := by
    by_contra! hh
    have hprod := mul_lt_mul_of_pos_right hh
      (show 0 < Real.sqrt 2+(14143/10000 : ℝ) by positivity)
    nlinarith only [hprod,hs2]
  have hq3ge : (50 : ℝ)^3 ≤ q^3 :=
    pow_le_pow_left₀ (by norm_num) (show 50 ≤ q by linarith) 3
  have hMlo : (7071/5000 : ℝ)*q^3 ≤ (M : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right hlo (pow_nonneg hqpos.le 3)
    nlinarith only [hh,hMfloor,hq3ge]
  have hMhi : (M : ℝ) ≤ (14143/10000 : ℝ)*q^3 :=
    hMhi0.trans (mul_le_mul_of_nonneg_right hhi (pow_nonneg hqpos.le 3))
  have hrecord := algebraic_sidon_bound hN (erdos_turan_bound hA hS)
    (sidon_L2_inequality hN1 hMpos hR4 hA hS)
  have hc : 2*Real.sqrt 2/3 ≤ 1 := by linarith
  have hcap : (A.card : ℝ) ≤ q^2+q+1 := by
    have hh := mul_le_mul_of_nonneg_right hc hqpos.le
    rw [←hq2] at hrecord
    change (A.card : ℝ) ≤ q^2 + (2*Real.sqrt 2/3)*q+4/9 at hrecord
    linarith
  change q^2/100 ≤ ((earlyMissing A M).card : ℝ) at hmany
  have hwgt := early_missing_weight A hMpos
  have hD : q^2/240 ≤ missingWeight A M := by linarith
  have hQ : Q = (M : ℝ)^2+4/3*((A.card : ℝ)-1)*(M : ℝ)+1/3-
      2*(M : ℝ)*missingWeight A M := innerNu_S_S_exact hMpos hA hS
  have hGram : ((A.card : ℝ)*(M : ℝ))^2 ≤ P*Q := sidon_Gram hN1 hMpos hA
  have hW : P ≤ (N : ℝ)-1+2/3*(M : ℝ)+205*T*(2 : ℝ)^(-R) :=
    innerNu_w_w_le hN1 hMposR hR4
  have heps : 205*T*(2 : ℝ)^(-R) < (0.003 : ℝ) := eps_lt hN
  have hP : P ≤ q^4+2/3*(M : ℝ) := by
    rw [←hq4] at hW
    linarith only [hW,heps]
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hQ0 : 0 ≤ Q := innerNu_self_nonneg hT (sidonS A (M : ℝ))
  have hB : Q ≤ (M : ℝ)^2+4/3*(A.card : ℝ)*(M : ℝ)+1/3-
      2*(M : ℝ)*missingWeight A M := by
    rw [hQ]
    linarith
  have henergy := (hGram.trans (mul_le_mul_of_nonneg_right hP hQ0)).trans
    (mul_le_mul_of_nonneg_left hB (show 0 ≤ q^4+2/3*(M : ℝ) by positivity))
  have h := coefficient_094 q (M : ℝ) (A.card : ℝ) (missingWeight A M)
    (by linarith) hMlo hMhi (by positivity) hcap hD henergy
  rw [hq2] at h
  exact h

/-- Any set exceeding the improved bound must realize all but fewer
than one percent of sqrt(N) of the early positive distances. -/
theorem leapfrog_obstruction {N : ℕ} (hN : 10^7 ≤ N)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ))
    (hlarge : Real.sqrt (N : ℝ)+(47/50 : ℝ)*(N : ℝ)^(4⁻¹ : ℝ)+3 <
      (A.card : ℝ)) :
    let q : ℝ := (N : ℝ)^(4⁻¹ : ℝ)
    let M : ℕ := Nat.floor (Real.sqrt 2*(N : ℝ)^(3/4 : ℝ))
    ((earlyMissing A M).card : ℝ) < q^2/100 := by
  intro q M
  by_contra! h
  exact (not_lt_of_ge (sidon_weighted_094 hN hA hS h)) hlarge


/-- The three nonnegative losses at the actual renewal scale.
Keeping them in a single equality prevents double-charging a deficit. -/
theorem actual_budget {N M : ℕ} (hN : 1 ≤ N) (hM : 0 < M)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ))
    (hR : 4 ≤ ((N : ℝ)-1+(M : ℝ))/(M : ℝ)) :
    let T : ℝ := (N : ℝ)-1+(M : ℝ)
    let W : ℝ := (N : ℝ)-1+2/3*(M : ℝ)+205*T*(2 : ℝ)^(-(T/(M : ℝ)))
    let B : ℝ := (M : ℝ)^2+4/3*((A.card : ℝ)-1)*(M : ℝ)+1/3
    let P : ℝ := innerNu T (sidonW (M : ℝ) T) (sidonW (M : ℝ) T)
    let Q : ℝ := innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ))
    let K : ℝ := (A.card : ℝ)*(M : ℝ)
    let L : ℝ := 2*(M : ℝ)*missingWeight A M
    W*B-K^2 = W*L+(P*Q-K^2)+(W-P)*Q ∧
      0 ≤ W*L ∧ 0 ≤ P*Q-K^2 ∧ 0 ≤ (W-P)*Q := by
  intro T W B P Q K L
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hT : 0 ≤ T := by dsimp [T]; linarith
  have hQ : Q = B-L := innerNu_S_S_exact hM hA hS
  have hP : P ≤ W := innerNu_w_w_le hN hMr hR
  have hCS : K^2 ≤ P*Q := sidon_Gram hN hM hA
  have hQ0 : 0 ≤ Q := innerNu_self_nonneg hT (sidonS A (M : ℝ))
  have hD : 0 ≤ missingWeight A M :=
    Finset.sum_nonneg fun d _ => kernelG_nonneg ((d : ℝ)/(M : ℝ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hW : 0 ≤ W := by
    dsimp [W]
    have he : 0 ≤ 205*T*(2 : ℝ)^(-(T/(M : ℝ))) := by positivity
    linarith
  obtain ⟨h1,h2,h3,_,_⟩ := budget_nonnegative W B P Q K L hQ hW hL hQ0 hP hCS
  exact ⟨budget_identity W B P Q K L hQ,h1,h2,h3⟩

#print axioms RenewalDeficitPort.actual_budget
#print axioms RenewalDeficitPort.kernel_half_lower
#print axioms RenewalDeficitPort.early_missing_weight
#print axioms RenewalDeficitPort.innerNu_self_nonneg
#print axioms RenewalDeficitPort.sidon_weighted_094
#print axioms RenewalDeficitPort.leapfrog_obstruction

end RenewalDeficitPort
