/-
Erdős #30 — cross-term `c·m²/log W` attack: exact cancellation identity,
dyadic summation, and conditional reduction (research, internal;
no ε, no δ, no coefficient for #30 claimed).

Context (inputs, not re-proved here): PR #24 defined, for Sidon atom
clusters `L₀ = R₀' ⊂ [0,D]`, `|L₀| = m`, subclusters `L_q` (smallest
`⌈qm⌉` points, `q ∈ [1/2,1]`), `S_q = 2 max L_q`,
`deficit(q,t) = #{l+r' > t} - |Δ(L₀) ∩ (t,S_q]| - |Δ(R₀') ∩ (t,S_q]|`.
PR #26 killed width-free scale selection (`c(W) = O(1/log W)`,
`W = D/m²`); PR #29 (`research/width-tail/WIDTH-TAIL.md` §1) proved the
dyadic-shell internal bound `Ω(m²/(log W)²)` and isolated the flip:

  **Cross-term lemma [open].** `∃ q ∈ [1/2,1], t ≤ S_q` with
  `deficit(q,t) ≥ c m²/log(2+W)`, or a Sidon family with max deficit
  `O(m²/(log W)²)`.

This file does NOT prove the cross-term lemma.  It proves the exact
scalar bookkeeping that any proof must beat, and reduces the lemma to
one named summation inequality:

  1. `deficit_eq_sq_add_cross`: at a dyadic shell of size `s` inside a
     prefix of size `n ≤ m` (threshold = shell top, so the ordered
     cross tail is `≥ 2sn - s²`), writing `shell` for the whole-atom
     difference count in the dyadic window,
     `deficit = s² + 2(s(n-s) - shell)` at the level of these bounds.
     Shell-only counting keeps `s² ≥ m²/K²` (`K` shells); the missing
     `log W` factor is exactly the cross term `s(n-s) - shell`:
     deficit exceeds the square bound iff `shell < s(n-s)`, and
     `deficit ≥ c m²/log(2+W)` iff
     `shell ≤ s(n-s) + s²/2 - c m²/(2 log(2+W))`
     (`deficit_ge_iff_shell_le`).  Whole-atom shell cancellation is
     therefore not a vague obstruction: it must refill `s(n-s)` at
     *every* scale to kill the lemma.
  2. `crossSum_eq`: summing the cross tails over dyadic shells,
     `Σ_j (2 s_j n_j - s_j²) = m²` exactly (`n_j` cumulative).
     Against the Sidon difference budget `Σ_j shell_j ≤ m(m-1)/2`
     (disjoint dyadic difference windows; input from PR #24 §1),
     `Σ_j deficit_j ≥ m` (`sum_deficit_ge`).  This is sharp for this
     summation alone: the budget cancels the cross sum to `O(m)`, so
     no `m²/log W` bound follows from dyadic summation + budget
     without an extra input (endpoint threshold `t = D`, where the
     shell is empty, or quantitative non-refill of `shell_j`).
     In the cluster family of PR #29 §1.2 the endpoint term is the
     whole deficit `2sm - s² ≍ m²/log W`; dyadic thresholds see only
     `≈ 2s²` per scale.  Any proof must therefore price the endpoint
     / prefix-maximum thresholds, not just dyadic shell tops.
  3. `exists_deficit_ge_of_sum_le_log`: conditional reduction — if a
     family of `K ≤ log(2+W)` thresholds has total deficit
     `≥ c m²` (the named missing summation inequality), then some
     threshold has `deficit ≥ c m²/log(2+W)`.  The hypothesis is
     stated, never assumed as an axiom.

Labels: REDUCTION / conditional.  ML/OWN = JCO remains the single open
gate; container not dispensed; no coefficient below `2√2/3` claimed.
No Palomar/upstream/external submission.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrossTerm

open Finset

/-! ## 1. Exact cancellation identity at one shell -/

/-- Cross tail lower bound: a shell of size `s` in a prefix of size
`n ≥ s` contributes ordered cross pairs `2sn - s² ≥ sn` and `≥ s²`.
The `sn` form is the cross term (shell × prefix); `s²` is the
shell-internal square bound of PR #29 §1.1. -/
theorem cross_tail_bounds {s n : ℝ} (hs : 0 ≤ s) (hsn : s ≤ n) :
    s * n ≤ 2 * s * n - s ^ 2 ∧ s ^ 2 ≤ 2 * s * n - s ^ 2 := by
  constructor <;> nlinarith [mul_nonneg hs (sub_nonneg.mpr hsn)]

/-- Exact decomposition: with `shell` the whole-atom difference count
in the dyadic window (counted for both ends, hence `2 * shell`),
`deficit = (2sn - s²) - 2·shell = s² + 2(s(n-s) - shell)`.
The cross term survives iff `shell < s(n-s)`. -/
theorem deficit_eq_sq_add_cross (s n shell : ℝ) :
    (2 * s * n - s ^ 2) - 2 * shell
      = s ^ 2 + 2 * (s * (n - s) - shell) := by ring

/-- The cross-term target at one scale is *equivalent* to a shell
non-refill inequality: `deficit ≥ c·m²/L` (with `L = log(2+W) > 0`)
iff `shell ≤ s(n-s) + s²/2 - c·m²/(2L)`.  Killing the lemma requires
refilling `s(n-s)` at every scale; proving it requires one scale
where refill fails by `Ω(m²/log W)`. -/
theorem deficit_ge_iff_shell_le {s n shell c m L : ℝ} (_hL : 0 < L) :
    c * m ^ 2 / L ≤ (2 * s * n - s ^ 2) - 2 * shell
      ↔ shell ≤ s * (n - s) + s ^ 2 / 2 - c * m ^ 2 / (2 * L) := by
  have hdiv : c * m ^ 2 / (2 * L) = (c * m ^ 2 / L) / 2 := by field_simp
  have hexp : s * (n - s) = s * n - s ^ 2 := by ring
  constructor <;> intro h <;> linarith [h]

/-- Endpoint threshold: at `t = D` (diameter) the shell is empty, so
deficit is the full cross tail.  If the top shell has size
`s ≥ m / K` inside the whole set (`n = m`), the endpoint deficit is
`≥ m² / K` — the `1/log W` rate when `K ≍ log W`, with no shell
cancellation.  This is the cluster-family argmax of PR #29 §1.2.
The open content is that some prefix endpoint behaves this way in
general; dyadic shell tops do not (see §2). -/
theorem endpoint_deficit_ge {s m K : ℝ} (hs : 0 ≤ s) (hm : 0 ≤ m)
    (hK : 0 < K) (hsm : s ≤ m) (hsK : m / K ≤ s) :
    m ^ 2 / K ≤ 2 * s * m - s ^ 2 := by
  have h1 : s * m ≤ 2 * s * m - s ^ 2 := (cross_tail_bounds hs hsm).1
  have h2 : m ^ 2 / K ≤ s * m := by
    have h3 : (m / K) * m ≤ s * m := mul_le_mul_of_nonneg_right hsK hm
    have h4 : m ^ 2 / K = (m / K) * m := by field_simp
    linarith [h3]
  linarith

/-! ## 2. Dyadic summation: exact cross sum, budget cancellation -/

/-- Sum of cross tails over shells with sizes `l`, starting from a
prefix of size `acc`: `Σ (2 s_j n_j - s_j²)` with `n_j` cumulative. -/
def crossSum : List ℝ → ℝ → ℝ
  | [], _ => 0
  | s :: l, acc => (2 * s * (acc + s) - s ^ 2) + crossSum l (acc + s)

/-- Exact identity: total cross tail over all dyadic shells is `m²`
(`m = acc + Σ s_j`).  No inequality is lost here. -/
theorem crossSum_eq (l : List ℝ) (acc : ℝ) :
    crossSum l acc = (acc + l.sum) ^ 2 - acc ^ 2 := by
  induction l generalizing acc with
  | nil => simp [crossSum]
  | cons s l ih =>
      simp only [crossSum, List.sum_cons]
      rw [ih (acc + s)]
      ring

/-- Dyadic summation against the difference budget gives only
`Σ deficit_j ≥ m`: cross sum `m²` minus twice the budget
`m(m-1)/2`.  Hence dyadic shell-top thresholds + budget alone cannot
yield `c m²/log W`; the endpoint/prefix-maximum thresholds or a
quantitative shell non-refill input are essential.  (Sharpness:
cluster family, PR #29 §1.2 — dyadic deficits `≈ 2s²`, endpoint
deficit `≍ m²/log W`.) -/
theorem sum_deficit_ge {m totalShell : ℝ}
    (hbudget : totalShell ≤ m * (m - 1) / 2) :
    m ≤ m ^ 2 - 2 * totalShell := by linarith

/-! ## 3. Conditional reduction to the summation inequality -/

/-- Pigeonhole over thresholds: total deficit `≥ c m²` over `K`
thresholds gives one threshold with deficit `≥ c m² / K`. -/
theorem exists_deficit_ge_of_sum {ι : Type*} (t : Finset ι)
    (deficit : ι → ℝ) {c m : ℝ} (hK : 0 < t.card)
    (hsum : c * m ^ 2 ≤ ∑ j ∈ t, deficit j) :
    ∃ j ∈ t, c * m ^ 2 / t.card ≤ deficit j := by
  by_contra h
  push Not at h
  have hlt : ∑ j ∈ t, deficit j < ∑ _j ∈ t, c * m ^ 2 / t.card := by
    apply Finset.sum_lt_sum
    · intro j hj; exact le_of_lt (h j hj)
    · obtain ⟨j, hj⟩ := Finset.card_pos.mp hK
      exact ⟨j, hj, h j hj⟩
  rw [Finset.sum_const, nsmul_eq_mul] at hlt
  have hcard : (t.card : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  field_simp at hlt
  linarith

/-- **Conditional cross-term bound (REDUCTION).**  If `K ≤ L`
thresholds (`L = log(2+W)` in the application, `K` dyadic shells)
have total deficit `≥ c m²` — the named missing summation
inequality, which §2 shows does *not* follow from dyadic shell tops
+ difference budget alone — then some threshold has
`deficit ≥ c m² / L = c m²/log(2+W)`.  No coefficient for #30 is
claimed; the hypothesis is the open cross-term content. -/
theorem exists_deficit_ge_of_sum_le_log {ι : Type*} (t : Finset ι)
    (deficit : ι → ℝ) {c m L : ℝ} (hc : 0 ≤ c) (_hL : 0 < L)
    (hK : 0 < t.card) (hKL : (t.card : ℝ) ≤ L)
    (hsum : c * m ^ 2 ≤ ∑ j ∈ t, deficit j) :
    ∃ j ∈ t, c * m ^ 2 / L ≤ deficit j := by
  obtain ⟨j, hj, hdef⟩ := exists_deficit_ge_of_sum t deficit hK hsum
  refine ⟨j, hj, le_trans ?_ hdef⟩
  apply div_le_div_of_nonneg_left _ _ hKL
  · positivity
  · exact_mod_cast hK

#print axioms cross_tail_bounds
#print axioms deficit_eq_sq_add_cross
#print axioms deficit_ge_iff_shell_le
#print axioms endpoint_deficit_ge
#print axioms crossSum_eq
#print axioms sum_deficit_ge
#print axioms exists_deficit_ge_of_sum
#print axioms exists_deficit_ge_of_sum_le_log

end CrossTerm
