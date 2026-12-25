/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TranslationDifferenceTransport

namespace SidonLagSplit
open Finset

private def binLo (N K i : ℕ) : ℤ := ((i*N/K:ℕ):ℤ)+1
private def binHi (N K i : ℕ) : ℤ := (((i+1)*N/K:ℕ):ℤ)

private theorem binLo_pos (N K i : ℕ) : 1≤binLo N K i := by
  unfold binLo
  have h : 0≤((i*N/K:ℕ):ℤ) := by positivity
  omega

private theorem binIndex_nat_iff {N K i p : ℕ} (hN : 0< N) (hK : 0< K) (hp : 0< p) :
    (K*p-1)/N=i ↔ i*N/K< p ∧ p≤ (i+1)*N/K := by
  have hkp := Nat.mul_pos hK hp
  constructor
  · intro he
    have hlo : i≤ (K*p-1)/N := he.ge
    have hhi : (K*p-1)/N< i+1 := by omega
    have h1 := (Nat.le_div_iff_mul_le hN).mp hlo
    have h2 := (Nat.div_lt_iff_lt_mul hN).mp hhi
    constructor
    · apply (Nat.div_lt_iff_lt_mul hK).mpr
      rw [Nat.mul_comm p K]
      omega
    · apply (Nat.le_div_iff_mul_le hK).mpr
      rw [Nat.mul_comm p K]
      omega
  · rintro ⟨hlo,hhi⟩
    have h1 := (Nat.div_lt_iff_lt_mul hK).mp hlo
    have h2 := (Nat.le_div_iff_mul_le hK).mp hhi
    rw [Nat.mul_comm p K] at h1 h2
    have h3 : i≤ (K*p-1)/N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
    have h4 : (K*p-1)/N< i+1 := (Nat.div_lt_iff_lt_mul hN).mpr (by omega)
    omega

private theorem binHi_le {N K i : ℕ} (hK : 0< K) (hi : i< K) :
    binHi N K i≤ (N:ℤ) := by
  unfold binHi
  have hle := Nat.mul_le_mul_right N (show i+1≤ K by omega)
  have hh := Nat.div_le_div_right hle (c:=K)
  have hKN : K*N/K=N := Nat.mul_div_cancel_left N hK
  rw [hKN] at hh
  exact_mod_cast hh

private theorem binFiber_interval (A : Finset ℤ) {N K i : ℕ}
    (hN : 0< N) (hK : 0< K) (hi : i< K) :
    binFiber A N K i=Icc (binLo N K i) (binHi N K i) \ reverseDifferences A := by
  ext d
  simp only [binFiber,unspentInterval,mem_filter,mem_sdiff,mem_Icc]
  constructor
  · rintro ⟨⟨⟨hd1,hdN⟩,hspent⟩,hbin⟩
    have hp : 0< d.natAbs := by omega
    obtain ⟨hlo,hhi⟩ := (binIndex_nat_iff hN hK hp).mp hbin
    unfold binLo binHi
    exact ⟨⟨by omega,by omega⟩,hspent⟩
  · rintro ⟨⟨hlo,hhi⟩,hspent⟩
    have hd1 : 1≤ d := (binLo_pos N K i).trans hlo
    have hdN : d≤ (N:ℤ) := hhi.trans (binHi_le hK hi)
    have hp : 0< d.natAbs := by omega
    have hlow : i*N/K< d.natAbs := by unfold binLo at hlo; omega
    have hhigh : d.natAbs≤ (i+1)*N/K := by unfold binHi at hhi; omega
    exact ⟨⟨⟨hd1,hdN⟩,hspent⟩,(binIndex_nat_iff hN hK hp).mpr ⟨hlow,hhigh⟩⟩

private theorem bin_interval_width {N K i : ℕ} (hK : 0< K) :
    ((Icc (binLo N K i) (binHi N K i)).card:ℚ)≤ (N:ℚ)/K+1 := by
  let a := i*N/K
  let b := (i+1)*N/K
  have hab : a≤ b := Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ i))
  have h1 : i*N< (a+1)*K := (Nat.div_lt_iff_lt_mul hK).mp (Nat.lt_succ_self a)
  have h2 : b*K≤ (i+1)*N := Nat.div_mul_le_self _ _
  have hcard : (Icc (binLo N K i) (binHi N K i)).card=b-a := by
    rw [Int.card_Icc]
    unfold binLo binHi
    change ((b:ℤ)+1-((a:ℤ)+1)).toNat=b-a
    omega
  rw [hcard,Nat.cast_sub hab]
  have h1' : (i:ℚ)*N< ((a:ℚ)+1)*K := by exact_mod_cast h1
  have h2' : (b:ℚ)*K≤ ((i:ℚ)+1)*N := by exact_mod_cast h2
  have hKpos : (0:ℚ)< K := by exact_mod_cast hK
  have hKne := ne_of_gt hKpos
  have hEq : (N:ℚ)/K+1=((N:ℚ)+K)/K := by field_simp [hKne]
  rw [hEq]
  apply (le_div_iff₀ hKpos).mpr
  nlinarith

private theorem bin_ideal_mass_bound {N K i : ℕ} (hN : 0< N) (hK : 0< K) (hi : i< K) :
    (∑ d∈Icc (binLo N K i) (binHi N K i),(d:ℚ)/((N:ℚ)+1))≤
      (N:ℚ)*idealBin K i+(N:ℚ)/(2*(K:ℚ)^2)+1 := by
  let J := Icc (binLo N K i) (binHi N K i)
  have hKpos : (0:ℚ)< K := by exact_mod_cast hK
  have hNpos : (0:ℚ)< N := by exact_mod_cast hN
  have hMpos : (0:ℚ)< (N:ℚ)+1 := by positivity
  have hterm : ∀ d∈J,(d:ℚ)/((N:ℚ)+1)≤ ((i:ℚ)+1)/K := by
    intro d hd
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hd
    have hd0 : 0≤ d := (show (0:ℤ)≤1 by norm_num).trans ((binLo_pos N K i).trans hlo)
    have hh : d.natAbs≤ (i+1)*N/K := by unfold binHi at hhi; omega
    have hprod := (Nat.le_div_iff_mul_le hK).mp hh
    have hprod' : (d:ℚ)*K≤ ((i:ℚ)+1)*N := by
      have hdabs : (d.natAbs:ℤ)=d := by omega
      have hpZ : (d.natAbs:ℤ)*(K:ℤ)≤ ((i:ℤ)+1)*(N:ℤ) := by exact_mod_cast hprod
      rw [hdabs] at hpZ
      exact_mod_cast hpZ
    apply (div_le_div_iff₀ hMpos hKpos).mpr
    nlinarith
  have hs := sum_le_sum hterm
  rw [sum_const,nsmul_eq_mul] at hs
  have hwidth := bin_interval_width (N:=N) (i:=i) hK
  have hm := mul_le_mul_of_nonneg_right hwidth (by positivity : 0≤ ((i:ℚ)+1)/K)
  have hf : ((i:ℚ)+1)/K≤ 1 := by
    apply (div_le_iff₀ hKpos).mpr
    rw [one_mul]
    exact_mod_cast (show i+1≤ K by omega)
  have hKne := ne_of_gt hKpos
  have he : ((N:ℚ)/K+1)*(((i:ℚ)+1)/K)=
      (N:ℚ)*idealBin K i+(N:ℚ)/(2*(K:ℚ)^2)+((i:ℚ)+1)/K := by
    unfold idealBin
    field_simp [hKne]
    ring
  change ∑ d∈J,(d:ℚ)/((N:ℚ)+1)≤ _
  nlinarith

/-- Actual all-input finite bin discrepancy, derived entirely from
the explicit sliding-window square-error certificate. -/
def actualBinError (A : Finset ℤ) (N H K : ℕ) (E : ℚ) : ℚ :=
  1/(2*(K:ℚ)^2)+1/(N:ℚ)+|1-(A.card:ℚ)^2/((N:ℚ)+1)|+
    4*(A.card:ℚ)*intervalSlack A N H E/(N:ℚ)

theorem actual_bin_discrepancy {A : Finset ℤ} {N H K : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hN : 0< N)
    (hH : 0< H) (hK : 0< K) (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2)
    (i : ℕ) (hi : i< K) :
    ((binFiber A N K i).card:ℚ)/(N:ℚ)≤ idealBin K i+actualBinError A N H K E := by
  rw [binFiber_interval A hN hK hi]
  have hlo : 1≤ binLo N K i := binLo_pos N K i
  have hhi := binHi_le (N:=N) hK hi
  have hu := unspent_interval_discrepancy hS hbox hH hE hE2 hlo hhi
  have hm := bin_ideal_mass_bound (N:=N) hN hK hi
  have hNpos : (0:ℚ)< N := by exact_mod_cast hN
  apply (div_le_iff₀ hNpos).mpr
  unfold actualBinError
  have he : (idealBin K i+(1/(2*(K:ℚ)^2)+1/(N:ℚ)+
      |1-(A.card:ℚ)^2/((N:ℚ)+1)|+
      4*(A.card:ℚ)*intervalSlack A N H E/(N:ℚ)))*(N:ℚ)=
      (N:ℚ)*idealBin K i+(N:ℚ)/(2*(K:ℚ)^2)+1+
        (N:ℚ)*|1-(A.card:ℚ)^2/((N:ℚ)+1)|+
        4*(A.card:ℚ)*intervalSlack A N H E := by
    have hNne := ne_of_gt hNpos
    have hKne : (K:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hK)
    field_simp [hNne,hKne]
    ring
  rw [he]
  linarith

/-- Every premise is now an explicit finite arithmetic certificate:
no external equidistribution assumption is used. -/
theorem globalFiberRecords_window_certificate {A : Finset ℤ} {N H K : ℕ} {E : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hN : 0< N)
    (hH : 0< H) (hK : 0< K) (hE : 0≤ E) (hE2 : windowErrorBudget A N H≤ E^2) :
    let δ := actualBinError A N H K E
    ((globalFiberRecords A).card:ℚ)/(N:ℚ)^2≤
      ((K:ℚ)+1)*((K:ℚ)^2+K+1)/(24*(K:ℚ)^3)+
        (K:ℚ)*δ+(K:ℚ)*((K:ℚ)+1)*δ^2/2 := by
  have hδ : 0≤ actualBinError A N H K E := by
    unfold actualBinError intervalSlack
    positivity
  exact globalFiberRecords_normalized_bins hS (fun a ha=>mem_Icc.mp (hbox ha)) hN hK _ hδ
    (fun i hi=>actual_bin_discrepancy hS hbox hN hH hK hE hE2 i hi)

#print axioms actual_bin_discrepancy
#print axioms globalFiberRecords_window_certificate

/-- A rational normalized scale certificate suffices without constructing
a square root of the variance budget. The two inequalities tend to
hold with arbitrarily small tau whenever H/N→0, nH/N→∞, n²/N→1. -/
theorem window_error_from_scale (A : Finset ℤ) {N H : ℕ} {τ : ℚ}
    (hH : 0<H) (hτ : 0≤ τ)
    (h1 : (N:ℚ)+H≤ (τ^2/2)*((A.card:ℚ)*H))
    (h2 : (N:ℚ)+H≤ (1+τ^2/2)*(A.card:ℚ)^2) :
    windowErrorBudget A N H≤ (τ*(A.card:ℚ)*H)^2 := by
  have hT : 0≤ (N:ℚ)+H := by positivity
  have hh1 := mul_le_mul_of_nonneg_right h1 (by positivity : 0≤ (A.card:ℚ)*H)
  have hh2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (H:ℚ))
  have hm : (H:ℚ)*((H:ℚ)-1)≤ (H:ℚ)^2 := by nlinarith
  have hh3 := mul_le_mul_of_nonneg_left hm hT
  have hcast : ((H-1:ℕ):ℚ)=(H:ℚ)-1 := by
    have hh : ((H-1:ℕ):ℚ)+1=H := by exact_mod_cast (show H-1+1=H by omega)
    linarith
  unfold windowErrorBudget
  push_cast
  rw [hcast]
  nlinarith

/-- The final finite certificate uses normalized scale comparisons only;
no distribution or square-root premise remains. -/
theorem globalFiberRecords_scale_certificate {A : Finset ℤ} {N H K : ℕ} {τ : ℚ}
    (hS : Sidon (fun m=>m∈A)) (hbox : A⊆ markBox N) (hN : 0<N)
    (hH : 0<H) (hK : 0<K) (hτ : 0≤ τ)
    (h1 : (N:ℚ)+H≤ (τ^2/2)*((A.card:ℚ)*H))
    (h2 : (N:ℚ)+H≤ (1+τ^2/2)*(A.card:ℚ)^2) :
    let δ := 1/(2*(K:ℚ)^2)+1/(N:ℚ)+|1-(A.card:ℚ)^2/((N:ℚ)+1)|+
      4*(A.card:ℚ)^2/(N:ℚ)*((H:ℚ)/((N:ℚ)+1)+τ)
    ((globalFiberRecords A).card:ℚ)/(N:ℚ)^2≤
      ((K:ℚ)+1)*((K:ℚ)^2+K+1)/(24*(K:ℚ)^3)+
        (K:ℚ)*δ+(K:ℚ)*((K:ℚ)+1)*δ^2/2 := by
  let E := τ*(A.card:ℚ)*H
  have hE : 0≤ E := by unfold E; positivity
  have hE2 : windowErrorBudget A N H≤ E^2 := window_error_from_scale A hH hτ h1 h2
  have hh := globalFiberRecords_window_certificate hS hbox hN hH hK hE hE2
  dsimp only at hh ⊢
  have hHne : (H:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hH)
  have hNne : (N:ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hMne : ((N:ℚ)+1)≠0 := by positivity
  have he : actualBinError A N H K E=
      1/(2*(K:ℚ)^2)+1/(N:ℚ)+|1-(A.card:ℚ)^2/((N:ℚ)+1)|+
        4*(A.card:ℚ)^2/(N:ℚ)*((H:ℚ)/((N:ℚ)+1)+τ) := by
    unfold actualBinError intervalSlack E
    field_simp [hHne,hNne,hMne]
  rw [he] at hh
  exact hh

#print axioms window_error_from_scale
#print axioms globalFiberRecords_scale_certificate

end SidonLagSplit
