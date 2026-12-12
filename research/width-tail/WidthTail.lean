/-
Erdős #30 — width-priced selection / tail pricing, finite core
(research, internal; no ε, no δ, no coefficient for #30 claimed).

Context (inputs, not re-proved here): PR #26 killed scale selection
with no width hypothesis and left `c(W) = O(1/log W)`, `W = D/m^2`,
with candidate sharp rate `c(W) ≍ 1/log W`; PR #27 split the kernel
HIDE residual into an edge half (priced quadratically) and a tail
half (exact, open): price `#{missing lags in (H, αH]} = o(N^{1/2})`
on near-extremal profile class `𝒫`, or `μ_tail ≤ δ/2`.

This file proves the finite/scalar cores of the two attacks in the
companion note `WIDTH-TAIL.md`:

  1. Dyadic-shell selection (generalized subcluster): `m` points
     assigned to `K` shells, each shell contained in a dyadic
     interval `(X, 2X]`, give a shell `B` with `|B| ≥ m/K` whose
     internal pair-sum tail above `2X` is all `|B|^2 ≥ (m/K)^2`
     pairs and whose internal differences are all `≤ X`.
     With `K ≈ log2 W + 1` this is a `Ω(1/(log W)^2)` internal
     deficit.  It is NOT the C-ALIGN deficit of PR #24/#26: there
     the shell term counts differences of the whole atom cluster,
     not of `B`, and the subcluster is a prefix.  The gap between
     `(log W)^{-2}` (here) and `(log W)^{-1}` (falsifier upper
     bound, cluster-family computation in the note) is exactly the
     cross-term / prefix-cancellation lemma stated open in the note.

  2. Tail pricing by a larger-scale budget (exact dichotomy):
     missing lags in `(H, αH]` pay boxcar mass at any larger scale
     `sH`, `s > α`, at least `|T| (s-α)/(s^2 H)`.  Hence the scaled
     tail count `|T|/H` is at most `s^2/(s-α)` times the larger-scale
     mass: tail pricing is equivalent to strict slack of the
     larger-scale budget below an explicit threshold, and failure
     of tail pricing forces a quantitative larger-scale missing
     mass (ML visible at scale `s`).  Lag weights alone cannot do
     better: the per-lag larger-scale weight on the tail is also
     at most `1/(sH)`, so the two masses are comparable up to the
     explicit factor `s/(s-α)` on this lag band.

No coefficient below `2√2/3`, no uniform ε/δ, and no statement
about near-extremal `𝒫` is claimed.  ML/OWN = JCO remains one gate.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace WidthTail

open Finset

/-! ## 1. Dyadic-shell selection -/

/-- Pigeonhole: some shell of a `K`-shell assignment of an `m`-point
set contains at least `m / K` points (real form). -/
theorem exists_shell_card_ge {ι : Type*} [DecidableEq ι] (A : Finset ι)
    {K : ℕ} (hK : 0 < K) (shell : ι → Fin K) :
    ∃ k : Fin K, (A.card : ℝ) / K ≤ ((A.filter (fun a => shell a = k)).card : ℝ) := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hsum : ∑ k : Fin K, (A.filter (fun a => shell a = k)).card = A.card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := A) (t := Finset.univ)
      (f := shell) (fun a _ => Finset.mem_univ (shell a))
    simpa using h.symm
  have hlt : ∑ k : Fin K, ((A.filter (fun a => shell a = k)).card : ℝ)
      < ∑ _k : Fin K, (A.card : ℝ) / K := by
    apply Finset.sum_lt_sum
    · intro k _; exact le_of_lt (h k)
    · exact ⟨⟨0, hK⟩, Finset.mem_univ _, h ⟨0, hK⟩⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp at hlt
  have hsum' : (∑ k : Fin K, ((A.filter (fun a => shell a = k)).card : ℝ))
      = A.card := by
    rw [← Nat.cast_sum, hsum]
  rw [hsum'] at hlt
  exact lt_irrefl _ hlt

/-- Internal shell deficit: if `B ⊆ (X, 2X]` then every pair sum
exceeds `2X` (tail is all `|B|^2` pairs) and every difference
`a - b` with `a, b ∈ B` is at most `X` (internal shell above `2X`
is empty, in fact above `X`). -/
theorem shell_tail_and_diff {B : Finset ℕ} {X : ℕ}
    (hB : ∀ b ∈ B, X < b ∧ b ≤ 2 * X) :
    (∀ a ∈ B, ∀ b ∈ B, 2 * X < a + b) ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≤ b + X) := by
  constructor
  · intro a ha b hb
    have := (hB a ha).1
    have := (hB b hb).1
    omega
  · intro a ha b hb
    have h1 := (hB a ha).2
    have h2 := (hB b hb).1
    omega

/-- Width-priced shell selection, combined form: `m` points in
`K` dyadic shells `(X k, 2 X k]` yield a shell `B` with
`|B| ≥ m / K`, all pair sums `> 2 X k`, all internal differences
`≤ X k`, hence internal tail `|B|^2 ≥ (m/K)^2`.  With
`K = ⌈log2 W⌉ + 1` shells covering `[0, W m^2]` this is the
`Ω((log W)^{-2})` internal bound; see the note for why the
C-ALIGN (prefix, whole-atom shell) version is not implied. -/
theorem exists_width_priced_shell (A : Finset ℕ) {K : ℕ} (hK : 0 < K)
    (shell : ℕ → Fin K) (X : Fin K → ℕ)
    (hA : ∀ a ∈ A, X (shell a) < a ∧ a ≤ 2 * X (shell a)) :
    ∃ k : Fin K, ∃ B : Finset ℕ, B ⊆ A ∧
      (A.card : ℝ) / K ≤ B.card ∧
      ((A.card : ℝ) / K) ^ 2 ≤ (B.card : ℝ) ^ 2 ∧
      (∀ a ∈ B, ∀ b ∈ B, 2 * X k < a + b) ∧
      (∀ a ∈ B, ∀ b ∈ B, a ≤ b + X k) := by
  obtain ⟨k, hk⟩ := exists_shell_card_ge A hK shell
  refine ⟨k, A.filter (fun a => shell a = k), Finset.filter_subset _ _, hk, ?_, ?_, ?_⟩
  · apply pow_le_pow_left₀ _ hk
    positivity
  · intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have ha' := hA a ha.1
    have hb' := hA b hb.1
    rw [ha.2] at ha'
    rw [hb.2] at hb'
    omega
  · intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    have ha' := hA a ha.1
    have hb' := hA b hb.1
    rw [ha.2] at ha'
    rw [hb.2] at hb'
    omega

/-! ## 2. Tail pricing by a larger-scale budget -/

/-- Boxcar lag weight at window `W`: `(W - d) / W^2` for `d < W`,
else `0`.  (Same normalization as PR #27's `boxWeight`.) -/
noncomputable def boxWeight (W d : ℝ) : ℝ := max (W - d) 0 / W ^ 2

theorem boxWeight_nonneg {W : ℝ} (hW : 0 < W) (d : ℝ) :
    0 ≤ boxWeight W d := by
  unfold boxWeight
  positivity

/-- Per-lag lower bound on the tail band: a lag `d ≤ α H` pays
larger-scale (`sH`, `s > α`) boxcar weight at least
`(s - α) / (s^2 H)`. -/
theorem boxWeight_tail_lower {H α s d : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hαs : α < s) (hd : d ≤ α * H) :
    (s - α) / (s ^ 2 * H) ≤ boxWeight (s * H) d := by
  unfold boxWeight
  have h1 : (s - α) * H ≤ s * H - d := by
    have : α * H ≤ s * H := by nlinarith [hαs.le, hH.le]
    linarith
  have h2 : (s - α) * H ≤ max (s * H - d) 0 := le_max_of_le_left h1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc (s - α) * (s * H) ^ 2
      = ((s - α) * H) * (s ^ 2 * H) := by ring
    _ ≤ max (s * H - d) 0 * (s ^ 2 * H) := by
        apply mul_le_mul_of_nonneg_right h2
        positivity

/-- Per-lag upper bound: boxcar weight at window `sH` is at most
`1 / (sH)` at every lag.  Together with `boxWeight_tail_lower`
this pins the tail-band larger-scale mass to the tail count up to
the explicit factor `s / (s - α)`: no lag-weight argument prices
the tail beyond this comparison. -/
theorem boxWeight_le_inv {H s d : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hd : 0 ≤ d) :
    boxWeight (s * H) d ≤ 1 / (s * H) := by
  unfold boxWeight
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : max (s * H - d) 0 ≤ s * H := by
    apply max_le <;> linarith [mul_pos hs hH]
  calc max (s * H - d) 0 * (s * H)
      ≤ (s * H) * (s * H) :=
        mul_le_mul_of_nonneg_right h2 (mul_pos hs hH).le
    _ = 1 * (s * H) ^ 2 := by ring

/-- Tail mass comparison: for a finite set `T` of missing lags in
the tail band `d ≤ α H` (the application is `(H, αH]`), the
larger-scale boxcar mass over `T` is comparable to the scaled
tail count `|T| / H`, with explicit constants:
`(s-α)/s^2 * (|T|/H) ≤ mass ≤ (1/s) * (|T|/H)`. -/
theorem tail_mass_comparable {H α s : ℝ} (hH : 0 < H) (hs : 0 < s)
    (hαs : α < s) (T : Finset ℕ)
    (hT : ∀ d ∈ T, (d : ℝ) ≤ α * H) :
    (s - α) / s ^ 2 * (T.card / H)
      ≤ ∑ d ∈ T, boxWeight (s * H) d ∧
    ∑ d ∈ T, boxWeight (s * H) d ≤ 1 / s * (T.card / H) := by
  constructor
  · calc (s - α) / s ^ 2 * (T.card / H)
        = ∑ _d ∈ T, (s - α) / (s ^ 2 * H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp
      _ ≤ ∑ d ∈ T, boxWeight (s * H) d := by
          apply Finset.sum_le_sum
          intro d hd
          exact boxWeight_tail_lower hH hs hαs (hT d hd)
  · calc ∑ d ∈ T, boxWeight (s * H) d
        ≤ ∑ _d ∈ T, 1 / (s * H) := by
          apply Finset.sum_le_sum
          intro d _
          exact boxWeight_le_inv hH hs (by positivity)
      _ = 1 / s * (T.card / H) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          field_simp

/-- Tail-pricing dichotomy (exact threshold): if the larger-scale
mass over the tail band is at most `(s-α)/(2 s^2) * δ`, then the
scaled tail count is at most `δ / 2` (tail priced, PR #27 residual
closed at this scale); contrapositively, scaled tail count
`> δ / 2` forces larger-scale mass `> (s-α)/(2 s^2) * δ`
(missing mass visible at scale `s`).  No hypothesis on `𝒫` is
used or proved: which horn holds on near-extremal sets is the
open input. -/
theorem tail_priced_of_larger_mass_le {H α s δ : ℝ} (hH : 0 < H)
    (hs : 0 < s) (hαs : α < s) (T : Finset ℕ)
    (hT : ∀ d ∈ T, (d : ℝ) ≤ α * H)
    (hmass : ∑ d ∈ T, boxWeight (s * H) d
      ≤ (s - α) / (2 * s ^ 2) * δ) :
    T.card / H ≤ δ / 2 := by
  have h := (tail_mass_comparable hH hs hαs T hT).1
  have hpos : 0 < (s - α) / s ^ 2 := by positivity
  have hle : (s - α) / s ^ 2 * (T.card / H)
      ≤ (s - α) / s ^ 2 * (δ / 2) := by
    have heq : (s - α) / (2 * s ^ 2) * δ = (s - α) / s ^ 2 * (δ / 2) := by
      field_simp
    exact le_trans h (hmass.trans_eq heq)
  exact le_of_mul_le_mul_left hle hpos

theorem larger_mass_gt_of_tail_gt {H α s δ : ℝ} (hH : 0 < H)
    (hs : 0 < s) (hαs : α < s) (T : Finset ℕ)
    (hT : ∀ d ∈ T, (d : ℝ) ≤ α * H)
    (htail : δ / 2 < T.card / H) :
    (s - α) / (2 * s ^ 2) * δ
      < ∑ d ∈ T, boxWeight (s * H) d := by
  by_contra h
  simp only [not_lt] at h
  exact absurd (tail_priced_of_larger_mass_le hH hs hαs T hT h)
    (not_le_of_gt htail)

end WidthTail

#print axioms WidthTail.exists_shell_card_ge
#print axioms WidthTail.shell_tail_and_diff
#print axioms WidthTail.exists_width_priced_shell
#print axioms WidthTail.boxWeight_tail_lower
#print axioms WidthTail.boxWeight_le_inv
#print axioms WidthTail.tail_mass_comparable
#print axioms WidthTail.tail_priced_of_larger_mass_le
#print axioms WidthTail.larger_mass_gt_of_tail_gt
