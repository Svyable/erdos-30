/-
  Erdős Problem #30, variant `isEquivalent_sqrt`: `h(N) ~ √N`.

  Statement copied byte-for-byte from
  `FormalConjectures/ErdosProblems/30.lean` (google-deepmind/formal-conjectures,
  `main`, fetched live 2026-12-10; theorem at lines 137–139 there, body still
  `sorry`, no `formal_proof` link):

      theorem erdos_30.variants.isEquivalent_sqrt :
          (fun N => (h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt

  Proof. Upper bound: Lindström (`Erdos30.lindstrom`, already in this repo),
  `h N ≤ √N + N^(1/4) + 1`. Lower bound: a Bose–Chowla Sidon set of size `p`
  inside `{1, …, p²}` for every prime `p` (primitive element `θ` of
  `GF(p²)`; the exponents `a` with `θ^a = θ + c`, `c ∈ GF(p)`, form a Sidon
  set modulo `p² - 1`, hence in the integers), combined with prime gaps
  being `o(x)` (`prime_gap_o`, from the vendored PrimeNumberTheoremAnd
  medium PNT in `PrimeNumberTheoremAnd/`, `MediumTheta.lean`,
  `PrimeGap.lean`) applied at `x = √N`. This gives
  `(1 - ε)√N ≤ h N` eventually for every `ε > 0`, and the two bounds give
  `h N - √N = o(√N)`.

  This is a formalization of classical results (Bose–Chowla 1962/63;
  Lindström 1969; the prime number theorem), not new mathematics.
-/
import Erdos30
import PrimeGap
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Asymptotics

namespace Erdos30

/-- **Bose–Chowla.** For every prime `p` there is a Sidon set of size `p`
inside `{1, …, p²}`. -/
private lemma exists_sidon_card_prime {p : ℕ} (hp : p.Prime) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 (p ^ 2) ∧ A.card = p ∧
      IsSidon (A : Set ℕ) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- `K = GF(p²)`, `θ` a primitive element (generator of `Kˣ`).
  set K := GaloisField p 2 with hK
  have : Fintype K := Fintype.ofFinite K
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  set θ : K := (g : K) with hθ
  have hθ0 : θ ≠ 0 := Units.ne_zero g
  have hcardK : Fintype.card K = p ^ 2 := by
    have h := GaloisField.card p 2 (by norm_num)
    rwa [Nat.card_eq_fintype_card] at h
  have horder : orderOf g = p ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
      Fintype.card_units, hcardK]
  -- `θ` is not in the prime subfield: otherwise `θ ^ (p - 1) = 1`,
  -- contradicting `orderOf g = p² - 1 > p - 1`.
  have hθ_not : ∀ c : ZMod p, θ ≠ algebraMap (ZMod p) K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp only [map_zero] at hc
      exact hθ0 hc
    have hpow : θ ^ (p - 1) = 1 := by
      rw [hc, ← map_pow]
      have h1 : c ^ (p - 1) = 1 := by
        have h := FiniteField.pow_card_sub_one_eq_one c hc0
        rwa [ZMod.card p] at h
      rw [h1, map_one]
    have hgpow : g ^ (p - 1) = 1 := by
      apply Units.ext
      simp only [Units.val_pow_eq_pow_val, Units.val_one]
      exact hpow
    have hdvd : orderOf g ∣ p - 1 :=
      orderOf_dvd_iff_pow_eq_one.mpr hgpow
    rw [horder] at hdvd
    have hle : p ^ 2 - 1 ≤ p - 1 :=
      Nat.le_of_dvd (by have := hp.two_le; omega) hdvd
    have hpp : p + 1 ≤ p ^ 2 := by
      calc p + 1 ≤ p + p := by have := hp.two_le; omega
        _ = 2 * p := by ring
        _ ≤ p * p := Nat.mul_le_mul_right p hp.two_le
        _ = p ^ 2 := by ring
    have := hp.two_le
    omega
  -- For each `c ∈ GF(p)`, `θ + c ≠ 0`, so `θ + c = θ ^ (f c)` for some
  -- exponent `f c < p² - 1`.
  have hex : ∀ c : ZMod p, ∃ n : ℕ, n < p ^ 2 - 1 ∧
      θ ^ n = θ + algebraMap (ZMod p) K c := by
    intro c
    have hne : θ + algebraMap (ZMod p) K c ≠ 0 := by
      intro h0
      apply hθ_not (-c)
      have : θ = -algebraMap (ZMod p) K c := by linear_combination h0
      rw [this, map_neg]
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp
      (hg (Units.mk0 (θ + algebraMap (ZMod p) K c) hne))
    -- Reduce the integer exponent modulo `orderOf g = p² - 1`.
    refine ⟨(z % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat, ?_, ?_⟩
    · have hpos : (0 : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) := by
        have hpp : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        have := hp.two_le
        exact_mod_cast (by omega : 0 < p ^ 2 - 1)
      have h1 : 0 ≤ z % ((p ^ 2 - 1 : ℕ) : ℤ) :=
        Int.emod_nonneg z (ne_of_gt hpos)
      have h2 : z % ((p ^ 2 - 1 : ℕ) : ℤ) < ((p ^ 2 - 1 : ℕ) : ℤ) :=
        Int.emod_lt_of_pos z hpos
      omega
    · have hgz : g ^ ((z % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat) =
          Units.mk0 (θ + algebraMap (ZMod p) K c) hne := by
        have h1 : g ^ z = g ^ (z % ((p ^ 2 - 1 : ℕ) : ℤ)) :=
          zpow_eq_zpow_emod' z (by rw [← horder]; exact pow_orderOf_eq_one g)
        have h2 : (0 : ℤ) ≤ z % ((p ^ 2 - 1 : ℕ) : ℤ) := by
          apply Int.emod_nonneg
          have hpp : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
          have := hp.two_le
          exact_mod_cast (by omega : (p ^ 2 - 1 : ℕ) ≠ 0)
        calc g ^ ((z % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat)
            = g ^ (((z % ((p ^ 2 - 1 : ℕ) : ℤ)).toNat : ℤ)) := by
              rw [zpow_natCast]
          _ = g ^ (z % ((p ^ 2 - 1 : ℕ) : ℤ)) := by
              rw [Int.toNat_of_nonneg h2]
          _ = g ^ z := h1.symm
          _ = Units.mk0 (θ + algebraMap (ZMod p) K c) hne := hz
      have hcoe := congrArg (fun u : Kˣ => (u : K)) hgz
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hcoe
      exact hcoe
  choose f hf_lt hf_eq using hex
  have hφinj : Function.Injective (algebraMap (ZMod p) K) :=
    RingHom.injective _
  have hf_inj : Function.Injective f := by
    intro c d hcd
    have h1 : θ + algebraMap (ZMod p) K c = θ + algebraMap (ZMod p) K d := by
      rw [← hf_eq c, ← hf_eq d, hcd]
    exact hφinj (add_left_cancel h1)
  refine ⟨Finset.univ.image (fun c => f c + 1), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_Icc]
    constructor
    · omega
    · have h1 := hf_lt c
      have hpp : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
      have := hp.two_le
      omega
  · rw [Finset.card_image_of_injective _ (fun c d hcd => hf_inj (by omega)),
      Finset.card_univ, ZMod.card p]
  · -- Sidon: `θ ^ (f x) * θ ^ (f z) = θ ^ (f y) * θ ^ (f w)` expands to
    -- `(θ + x)(θ + z) = (θ + y)(θ + w)`; since `θ ∉ GF(p)` this forces
    -- `x + z = y + w` and `x * z = y * w`, hence `{x, z} = {y, w}`.
    intro a ha b hb c hc d hd hsum
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp ha)
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb)
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hd)
    have hexp : f x + f z = f y + f w := by omega
    have heqK : (θ + algebraMap (ZMod p) K x) *
        (θ + algebraMap (ZMod p) K z) =
        (θ + algebraMap (ZMod p) K y) * (θ + algebraMap (ZMod p) K w) := by
      rw [← hf_eq x, ← hf_eq z, ← hf_eq y, ← hf_eq w, ← pow_add, ← pow_add,
        hexp]
    have heq2 : algebraMap (ZMod p) K (x + z) * θ +
        algebraMap (ZMod p) K (x * z) =
        algebraMap (ZMod p) K (y + w) * θ +
        algebraMap (ZMod p) K (y * w) := by
      rw [map_add, map_add, map_mul, map_mul]
      linear_combination heqK
    have hsum_eq : x + z = y + w := by
      by_contra hne
      have hcoeff : algebraMap (ZMod p) K (x + z - (y + w)) ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ hφinj]
        exact sub_ne_zero.mpr hne
      have h3 : algebraMap (ZMod p) K (x + z - (y + w)) * θ =
          algebraMap (ZMod p) K (y * w - x * z) := by
        simp only [map_sub, map_add, map_mul]
        have heq2' := heq2
        simp only [map_add, map_mul] at heq2'
        linear_combination heq2'
      have hθeq : θ = algebraMap (ZMod p) K
          ((y * w - x * z) / (x + z - (y + w))) := by
        rw [map_div₀, eq_div_iff hcoeff, mul_comm]
        exact h3
      exact hθ_not _ hθeq
    have hprod_eq : x * z = y * w := by
      apply hφinj
      rw [hsum_eq] at heq2
      exact add_left_cancel heq2
    have hroot : (x - y) * (x - w) = 0 := by
      linear_combination x * hsum_eq - hprod_eq
    rcases mul_eq_zero.mp hroot with hxy | hxw
    · have hx : x = y := sub_eq_zero.mp hxy
      have hz : z = w := by rw [hx] at hsum_eq; exact add_left_cancel hsum_eq
      exact Or.inl ⟨by rw [hx], by rw [hz]⟩
    · have hx : x = w := sub_eq_zero.mp hxw
      have hz : z = y := by rw [hx] at hsum_eq; linear_combination hsum_eq
      exact Or.inr ⟨by rw [hx], by rw [hz]⟩

/-- Lower bound: `(1 - ε)√N ≤ h N` eventually, for every `ε > 0`
(Bose–Chowla plus prime gaps `o(x)` at `x = √N`). -/
private lemma lower_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (1 - ε) * (N : ℝ).sqrt ≤ (h N : ℝ) := by
  have hgap := prime_gap_o (ε / 2) (by linarith)
  have htend : Tendsto (fun N : ℕ => (N : ℝ).sqrt) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually hgap] with N hN
  obtain ⟨p, hp, hpgt, hple⟩ := hN
  have hp2N : p ^ 2 ≤ N := by
    have h1 : (p : ℝ) ^ 2 ≤ ((N : ℝ).sqrt) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg p) hple 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at h1
    exact_mod_cast h1
  obtain ⟨A, hAsub, hAcard, hAsidon⟩ := exists_sidon_card_prime hp
  have hle : p ≤ h N := by
    show p ≤ Finset.maxSidonSubsetCard (Finset.Icc 1 N)
    rw [Finset.le_maxSidonSubsetCard_iff p hp.pos]
    exact ⟨A, hAsub.trans (Finset.Icc_subset_Icc le_rfl hp2N), hAcard,
      hAsidon⟩
  calc (1 - ε) * (N : ℝ).sqrt ≤ (1 - ε / 2) * (N : ℝ).sqrt :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    _ ≤ (p : ℝ) := hpgt.le
    _ ≤ (h N : ℝ) := by exact_mod_cast hle

/-- The Lindström error term is `o(√N)`, in explicit form. -/
private lemma upper_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (4⁻¹ : ℝ) + 1 ≤ c * (N : ℝ).sqrt := by
  have htend : Tendsto (fun N : ℕ => (N : ℝ) ^ (4⁻¹ : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (max 1 (2 / c)),
    eventually_ge_atTop 1] with N hq hN
  set q : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ) with hqdef
  have hq1 : (1 : ℝ) ≤ q := le_trans (le_max_left _ _) hq
  have hqc : 2 / c ≤ q := le_trans (le_max_right _ _) hq
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hsqrt : (N : ℝ).sqrt = q ^ 2 := by
    rw [Real.sqrt_eq_rpow, hqdef, ← Real.rpow_natCast ((N : ℝ) ^ (4⁻¹ : ℝ)) 2,
      ← Real.rpow_mul hNpos.le]
    norm_num
  have hcq : (2 : ℝ) ≤ c * q := by
    rw [div_le_iff₀ hc] at hqc
    linarith [hqc]
  rw [hsqrt]
  nlinarith [mul_le_mul_of_nonneg_right hcq (le_trans zero_le_one hq1), hq1]

/--
Combining Singer's lower bound [Si38] with the Erdős–Turán upper bound
[ErTu41]: $h(N) \sim N^{1/2}$.
(Here the lower bound is via Bose–Chowla in place of Singer, which gives the
same `(1 - ε)√N` bound; see the file header.)
-/
theorem erdos_30.variants.isEquivalent_sqrt :
    (fun N => (h N : ℝ)) ~[atTop] fun N => (N : ℝ).sqrt := by
  show ((fun N : ℕ => (h N : ℝ)) - fun N : ℕ => (N : ℝ).sqrt) =o[atTop]
    fun N : ℕ => (N : ℝ).sqrt
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [lower_eventually (c / 2) (by linarith),
    upper_small (c / 2) (by linarith)] with N hlow hup
  have hupper := lindstrom N
  have hsnn : (0 : ℝ) ≤ (N : ℝ).sqrt := Real.sqrt_nonneg _
  have hlow' : (N : ℝ).sqrt - (c / 2) * (N : ℝ).sqrt ≤ (h N : ℝ) := by
    have heq : (1 - c / 2) * (N : ℝ).sqrt =
        (N : ℝ).sqrt - (c / 2) * (N : ℝ).sqrt := by ring
    rwa [heq] at hlow
  have hcle : (c / 2) * (N : ℝ).sqrt ≤ c * (N : ℝ).sqrt := by
    have h1 : (0 : ℝ) ≤ c * (N : ℝ).sqrt := mul_nonneg hc.le hsnn
    have heq : c * (N : ℝ).sqrt = 2 * ((c / 2) * (N : ℝ).sqrt) := by ring
    linarith
  rw [Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hsnn,
    abs_le]
  constructor <;> linarith

#print axioms Erdos30.erdos_30.variants.isEquivalent_sqrt

end Erdos30
