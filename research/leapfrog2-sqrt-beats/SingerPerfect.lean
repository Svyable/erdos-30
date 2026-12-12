import Erdos30
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Singer's construction for prime `p`

J. Singer, *A theorem in finite projective geometry and some applications to number theory*,
Trans. AMS 43 (1938). For a generator `g` of `GF(p³)ˣ`, the `p + 1` exponents
`k < p² + p + 1` with `g ^ k ∈ GF(p) + GF(p) · g` form a Sidon set; shifting by one puts it in
`{1, …, p² + p + 1}` (`exists_singer_sidon`). Consequences: `p + 1 ≤ h (p² + p + 1)` and
`√N + 1/3 < h N` for infinitely many `N`.

Independent code written for this project; no external Singer formalization is used.
Classical mathematics, not a new theorem and not an Erdős #30 resolution: the margin
`(p+1) - √(p²+p+1) → 1/2`, so on the Leapfrog² scale this gives `C* ≥ 0` only.
-/

open Finset

/-- Translation invariance of the Sidon property (addition form). -/
theorem isSidon_map_add (A : Finset ℕ) (t : ℕ) (hS : IsSidon (A : Set ℕ)) :
    IsSidon ((A.map (addRightEmbedding t) : Finset ℕ) : Set ℕ) := by
  intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
  obtain ⟨a, ha, rfl⟩ := hi₁
  obtain ⟨c, hc, rfl⟩ := hj₁
  obtain ⟨b, hb, rfl⟩ := hi₂
  obtain ⟨d, hd, rfl⟩ := hj₂
  simp only [addRightEmbedding_apply] at hsum ⊢
  have hsum' : a + b = c + d := by omega
  rcases hS a ha c hc b hb d hd hsum' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

namespace FreeLean.Singer


noncomputable instance instFintypeGF3 (p : ℕ) [Fact p.Prime] : Fintype (GaloisField p 3) :=
  Fintype.ofFinite _

/-- `p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1)`. -/
lemma cube_sub_one (p : ℕ) [hp : Fact p.Prime] : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
  have h1 : 1 ≤ p := hp.out.one_lt.le
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring_nf; omega

lemma orderOf_gen {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ) (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) :
    orderOf g = p ^ 3 - 1 := by
  rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, GaloisField.card p 3 (by norm_num)]

/-- The prime field inside `(GaloisField p 3)`. -/
noncomputable abbrev ι {p : ℕ} [Fact p.Prime] : ZMod p →+* (GaloisField p 3) := algebraMap (ZMod p) (GaloisField p 3)

lemma ι_inj {p : ℕ} [Fact p.Prime] : Function.Injective (ι (p := p)) := (algebraMap (ZMod p) (GaloisField p 3)).injective

/-- `g` is not in the prime field. -/
lemma gen_not_mem {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ) (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) (c : ZMod p) : (g : (GaloisField p 3)) ≠ ι c := by
  intro hc
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpow : (g : (GaloisField p 3)) ^ p = g := by rw [hc, ← map_pow, ZMod.pow_card]
  have h1 : g ^ (p - 1) = 1 := by
    apply Units.ext
    have hg0 : (g : (GaloisField p 3)) ≠ 0 := g.ne_zero
    have : (g : (GaloisField p 3)) ^ (p - 1) * g = 1 * g := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), one_mul, hpow]
    simpa using mul_right_cancel₀ hg0 this
  have hdvd : orderOf g ∣ p - 1 := orderOf_dvd_of_pow_eq_one h1
  rw [orderOf_gen g hg] at hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  have : p ≤ p ^ 3 - p := by
    have : p * 2 ≤ p * (p * p) := Nat.mul_le_mul_left p (by nlinarith)
    have : p ^ 3 = p * (p * p) := by ring
    omega
  omega

/-- `1, g, g²` are linearly independent over `GF(p)`. -/
lemma indep {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ) (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) (α β γ : ZMod p) (h : ι α + ι β * (g : (GaloisField p 3)) + ι γ * (g : (GaloisField p 3)) ^ 2 = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  by_cases hγ : γ = 0
  · subst hγ
    by_cases hβ : β = 0
    · subst hβ
      simp only [map_zero, zero_mul, add_zero] at h
      exact ⟨ι_inj (by simpa using h), rfl, rfl⟩
    · exfalso
      apply gen_not_mem g hg (-α / β)
      rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero ι).mpr hβ)]
      simp only [map_zero, zero_mul, add_zero] at h
      linear_combination h
  · exfalso
    -- `W = GF(p) + GF(p) g` is closed under multiplication by `g`, so it contains all powers of `g`.
    set W : Finset (GaloisField p 3) := (univ : Finset (ZMod p × ZMod p)).image
      (fun xy => ι xy.1 + ι xy.2 * (g : (GaloisField p 3))) with hW
    have hWcard : W.card ≤ p ^ 2 := by
      calc W.card ≤ (univ : Finset (ZMod p × ZMod p)).card := card_image_le
        _ = p ^ 2 := by simp [ZMod.card, sq]
    have hg2 : (g : (GaloisField p 3)) ^ 2 = ι (-α / γ) + ι (-β / γ) * g := by
      have hγ' : ι γ ≠ 0 := (map_ne_zero ι).mpr hγ
      simp only [map_div₀, map_neg]
      field_simp
      linear_combination h
    have hmem : ∀ k : ℕ, ((g ^ k : (GaloisField p 3)ˣ) : (GaloisField p 3)) ∈ W := by
      intro k
      induction k with
      | zero => exact mem_image.mpr ⟨(1, 0), mem_univ _, by simp⟩
      | succ k ih =>
        obtain ⟨⟨x, y⟩, -, hxy⟩ := mem_image.mp ih
        refine mem_image.mpr ⟨(y * (-α / γ), x + y * (-β / γ)), mem_univ _, ?_⟩
        simp only [Units.val_pow_eq_pow_val] at hxy ⊢
        rw [pow_succ, ← hxy]
        simp only [map_mul, map_add]
        linear_combination (-(ι y)) * hg2
    have hinj : Set.InjOn (fun k : ℕ => ((g ^ k : (GaloisField p 3)ˣ) : (GaloisField p 3))) (Finset.range (p ^ 3 - 1)) := by
      intro a ha b hb hab
      have hab' : g ^ a = g ^ b := Units.ext hab
      have ha' : a < orderOf g := by rw [orderOf_gen g hg]; exact Finset.mem_range.mp ha
      have hb' : b < orderOf g := by rw [orderOf_gen g hg]; exact Finset.mem_range.mp hb
      exact pow_injOn_Iio_orderOf ha' hb' hab'
    have hsub : (Finset.range (p ^ 3 - 1)).image (fun k : ℕ => ((g ^ k : (GaloisField p 3)ˣ) : (GaloisField p 3))) ⊆ W := by
      intro z hz
      obtain ⟨k, -, rfl⟩ := mem_image.mp hz
      exact hmem k
    have := card_le_card hsub
    rw [card_image_of_injOn hinj, card_range] at this
    have : p ^ 3 - 1 ≤ p ^ 2 := this.trans hWcard
    have h3 : p ^ 3 = p * p ^ 2 := by ring
    have h4 : 2 * p ^ 2 ≤ p * p ^ 2 := Nat.mul_le_mul_right _ hp2
    have h5 : 4 ≤ p ^ 2 := by nlinarith
    omega

/-- `g ^ (p² + p + 1)` lies in the prime field (it is a `(p - 1)`-th root of unity). -/
lemma pow_m_mem {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ)
    (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) :
    ∃ t : ZMod p, t ≠ 0 ∧ ((g ^ (p ^ 2 + p + 1) : (GaloisField p 3)ˣ) : GaloisField p 3) = ι t := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  set x : GaloisField p 3 := ((g ^ (p ^ 2 + p + 1) : (GaloisField p 3)ˣ) : GaloisField p 3) with hx
  have hx1 : x ^ (p - 1) = 1 := by
    have : (g ^ (p ^ 2 + p + 1)) ^ (p - 1) = 1 := by
      rw [← pow_mul, mul_comm, ← cube_sub_one, ← orderOf_gen g hg, pow_orderOf_eq_one]
    rw [hx, ← Units.val_pow_eq_pow_val, this, Units.val_one]
  set S : Finset (GaloisField p 3) := (Polynomial.nthRoots (p - 1) (1 : GaloisField p 3)).toFinset
  have hS : S.card ≤ p - 1 :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  set T : Finset (GaloisField p 3) := ((univ : Finset (ZMod p)).filter (· ≠ 0)).image ι
  have hTS : T ⊆ S := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega), ← map_pow,
      ZMod.pow_card_sub_one_eq_one (mem_filter.mp ht).2, map_one]
  have hT : T.card = p - 1 := by
    rw [card_image_of_injective _ ι_inj, filter_ne' univ (0 : ZMod p), card_erase_of_mem (mem_univ _),
      card_univ, ZMod.card]
  have hTeq : T = S := eq_of_subset_of_card_le hTS (by omega)
  have hxS : x ∈ S := by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (by omega)]; exact hx1
  rw [← hTeq] at hxS
  obtain ⟨t, ht, hxt⟩ := mem_image.mp hxS
  exact ⟨t, (mem_filter.mp ht).2, hxt.symm⟩

/-- The `p + 1` points of the line `GF(p) + GF(p) g`, up to scalars: `1` and `g + c`. -/
noncomputable def lab {p : ℕ} [Fact p.Prime] (g : (GaloisField p 3)ˣ) :
    Option (ZMod p) → GaloisField p 3
  | none => 1
  | some c => g + ι c

lemma lab_ne_zero {p : ℕ} [Fact p.Prime] (g : (GaloisField p 3)ˣ)
    (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) (o : Option (ZMod p)) : lab g o ≠ 0 := by
  cases o with
  | none => simp [lab]
  | some c =>
    intro h; apply gen_not_mem g hg (-c); rw [map_neg]; exact eq_neg_of_add_eq_zero_left h

/-- Every point has an exponent below `p² + p + 1`. -/
lemma exists_idx {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ)
    (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) (o : Option (ZMod p)) :
    ∃ k, k < p ^ 2 + p + 1 ∧ ∃ s : ZMod p, s ≠ 0 ∧
      ((g ^ k : (GaloisField p 3)ˣ) : GaloisField p 3) = ι s * lab g o := by
  obtain ⟨t, ht0, ht⟩ := pow_m_mem g hg
  obtain ⟨j, hj⟩ := mem_powers_iff_mem_zpowers.mpr (hg (Units.mk0 _ (lab_ne_zero g hg o)))
  have hj' : ((g ^ j : (GaloisField p 3)ˣ) : GaloisField p 3) = lab g o := by
    have := congrArg Units.val hj; simpa using this
  refine ⟨j % (p ^ 2 + p + 1), Nat.mod_lt _ (by positivity), (t ^ (j / (p ^ 2 + p + 1)))⁻¹,
    inv_ne_zero (pow_ne_zero _ ht0), ?_⟩
  have hsplit : ((g ^ j : (GaloisField p 3)ˣ) : GaloisField p 3) =
      ι t ^ (j / (p ^ 2 + p + 1)) * ((g ^ (j % (p ^ 2 + p + 1)) : (GaloisField p 3)ˣ) : GaloisField p 3) := by
    conv_lhs => rw [← Nat.div_add_mod j (p ^ 2 + p + 1)]
    rw [pow_add, pow_mul, Units.val_mul, Units.val_pow_eq_pow_val (g ^ (p ^ 2 + p + 1)), ht]
  have hne : ι t ^ (j / (p ^ 2 + p + 1)) ≠ 0 := pow_ne_zero _ ((map_ne_zero ι).mpr ht0)
  rw [map_inv₀, map_pow, ← hj', hsplit, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Coefficients of `lab a * lab b` in the basis `1, g, g²`. -/
def k0 {p : ℕ} : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, none => 1
  | none, some d => d
  | some c, none => c
  | some c, some d => c * d

def k1 {p : ℕ} : Option (ZMod p) → Option (ZMod p) → ZMod p
  | none, none => 0
  | none, some _ => 1
  | some _, none => 1
  | some c, some d => c + d

def k2 {p : ℕ} : Option (ZMod p) → Option (ZMod p) → ZMod p
  | some _, some _ => 1
  | _, _ => 0

lemma lab_mul {p : ℕ} [Fact p.Prime] (g : (GaloisField p 3)ˣ) (a b : Option (ZMod p)) :
    lab g a * lab g b = ι (k0 a b) + ι (k1 a b) * (g : GaloisField p 3) +
      ι (k2 a b) * (g : GaloisField p 3) ^ 2 := by
  cases a <;> cases b <;> simp only [lab, k0, k1, k2, map_one, map_zero, map_mul, map_add] <;> ring

/-- Two pairs with the same sum and product agree up to order. -/
lemma pair_eq {F : Type*} [Field F] {c d c' d' : F} (h1 : c + d = c' + d') (h0 : c * d = c' * d') :
    (c = c' ∧ d = d') ∨ (c = d' ∧ d = c') := by
  have hroot : (c - c') * (c - d') = 0 := by linear_combination c * h1 - h0
  rcases mul_eq_zero.mp hroot with h | h
  · have e : c = c' := sub_eq_zero.mp h
    exact Or.inl ⟨e, by linear_combination h1 - e⟩
  · have e : c = d' := sub_eq_zero.mp h
    exact Or.inr ⟨e, by linear_combination h1 - e⟩

/-- **Key lemma.** If `lab a · lab b` and `lab c · lab d` agree up to a prime-field scalar,
then `{a, b} = {c, d}`. -/
lemma prod_eq {p : ℕ} [hp : Fact p.Prime] (g : (GaloisField p 3)ˣ)
    (hg : ∀ x : (GaloisField p 3)ˣ, x ∈ Subgroup.zpowers g) {a b c d : Option (ZMod p)} {l : ZMod p}
    (h : lab g a * lab g b = ι l * (lab g c * lab g d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [lab_mul, lab_mul] at h
  have h' : ι (k0 a b - l * k0 c d) + ι (k1 a b - l * k1 c d) * (g : GaloisField p 3) +
      ι (k2 a b - l * k2 c d) * (g : GaloisField p 3) ^ 2 = 0 := by
    simp only [map_sub, map_mul]; linear_combination h
  obtain ⟨h0, h1, h2⟩ := indep g hg _ _ _ h'
  cases a with
  | some a =>
    cases b with
    | some b =>
      cases c with
      | some c =>
        cases d with
        | some d =>
          simp only [k0, k1, k2] at h0 h1 h2
          have hl : l = 1 := by linear_combination -h2
          subst hl
          rcases pair_eq (c := a) (d := b) (c' := c) (d' := d) (by linear_combination h1) (by linear_combination h0) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Or.inl ⟨by rw [e1], by rw [e2]⟩
          · exact Or.inr ⟨by rw [e1], by rw [e2]⟩
        | none => simp [k2] at h2
      | none => cases d <;> simp [k2] at h2
    | none =>
      cases c <;> cases d <;> simp [k0, k1, k2] at h0 h1 h2 <;> subst_vars <;> simp_all <;>
        (obtain rfl : l = 1 := (by linear_combination -h1)) <;> linear_combination h0
  | none =>
    cases b <;> cases c <;> cases d <;> simp [k0, k1, k2] at h0 h1 h2 <;> subst_vars <;> simp_all <;>
        (obtain rfl : l = 1 := (by linear_combination -h1)) <;> linear_combination h0

end FreeLean.Singer

open FreeLean.Singer in
/-- **Singer's theorem (1938).**
For every prime `p` there is a Sidon set of `p + 1` elements in `{1, …, p² + p + 1}`. -/
theorem exists_singer_sidon (p : ℕ) [hp : Fact p.Prime] :
    ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 (p ^ 2 + p + 1) ∧ B.card = p + 1 ∧ IsSidon (B : Set ℕ) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 3)ˣ)
  choose idx hidx s hs0 hgs using exists_idx g hg
  have key : ∀ a b c d, idx a + idx b = idx c + idx d → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    intro a b c d hsum
    have e : ι (s a * s b) * (lab g a * lab g b) = ι (s c * s d) * (lab g c * lab g d) := by
      calc ι (s a * s b) * (lab g a * lab g b) = (ι (s a) * lab g a) * (ι (s b) * lab g b) := by
            rw [map_mul]; ring
        _ = ((g ^ (idx a + idx b) : (GaloisField p 3)ˣ) : GaloisField p 3) := by
            rw [← hgs, ← hgs, pow_add, Units.val_mul]
        _ = (ι (s c) * lab g c) * (ι (s d) * lab g d) := by
            rw [hsum, pow_add, Units.val_mul, hgs, hgs]
        _ = ι (s c * s d) * (lab g c * lab g d) := by rw [map_mul]; ring
    have hne : ι (s a * s b) ≠ 0 := (map_ne_zero ι).mpr (mul_ne_zero (hs0 a) (hs0 b))
    apply prod_eq g hg (l := (s c * s d) / (s a * s b))
    rw [map_div₀, div_mul_eq_mul_div, eq_div_iff hne, ← e, mul_comm]
  have hinj : Function.Injective idx := by
    intro a b hab
    rcases key a none b none (by rw [hab]) with h | h
    · exact h.1
    · exact h.1.trans h.2
  refine ⟨(Finset.univ.image idx).map (addRightEmbedding 1), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
      addRightEmbedding_apply] at hx
    obtain ⟨_, ⟨o, rfl⟩, rfl⟩ := hx
    have := hidx o
    rw [Finset.mem_Icc]; omega
  · rw [Finset.card_map, Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_option, ZMod.card]
  · apply isSidon_map_add
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hi₁ hj₁ hi₂ hj₂
    obtain ⟨a, rfl⟩ := hi₁
    obtain ⟨c, rfl⟩ := hj₁
    obtain ⟨b, rfl⟩ := hi₂
    obtain ⟨d, rfl⟩ := hj₂
    rcases key a b c d hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- The interval `{1, …, p² + p + 1}` holds a Sidon set of size `p + 1`. -/
theorem le_h_singer (p : ℕ) [Fact p.Prime] : p + 1 ≤ Erdos30.h (p ^ 2 + p + 1) := by
  obtain ⟨B, hB, hcard, hS⟩ := exists_singer_sidon p
  rw [← hcard]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB, hS⟩)

/-- Singer's margin: `h N > √N + 1/3` for infinitely many `N` (namely `N = p² + p + 1`). -/
theorem frequently_sqrt_add_third_lt_h :
    ∃ᶠ N : ℕ in Filter.atTop, Real.sqrt (N : ℝ) + 1 / 3 < Erdos30.h N := by
  rw [Filter.frequently_atTop]
  intro a
  obtain ⟨p, hpa, hp⟩ := Nat.exists_infinite_primes a
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨p ^ 2 + p + 1, by nlinarith, ?_⟩
  have hle : ((p + 1 : ℕ) : ℝ) ≤ (Erdos30.h (p ^ 2 + p + 1) : ℝ) := by
    exact_mod_cast le_h_singer p
  have hcast : (((p ^ 2 + p + 1 : ℕ)) : ℝ) = (p : ℝ) ^ 2 + p + 1 := by push_cast; ring
  have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hsq : Real.sqrt ((p : ℝ) ^ 2 + p + 1) < (p : ℝ) + 2 / 3 := by
    rw [Real.sqrt_lt' (by positivity)]; nlinarith
  rw [hcast]
  push_cast at hle
  linarith

#print axioms exists_singer_sidon
#print axioms le_h_singer
#print axioms frequently_sqrt_add_third_lt_h
