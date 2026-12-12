import Erdos30
import Mathlib.Tactic

/-!
# Two-joint saturation: qualitative impossibility ⇔ uniform gap

Backward spec for Erdős #30 (Sven, 2026-12-11).  The theorem we actually
want is a *fixed* `ε > 0` with, for all large `N` and integer Sidon
`A ⊆ [1, N]`,

  `|A| ≤ √N + (2√2/3 − ε) · N^(1/4)`.

The proof is required to have exactly two joints, sharing hypotheses and
normalization, with no gap between them:

* **Joint 1 (inverse / forced profile).**  Any admissible sequence whose
  normalized excess score approaches the ceiling `2√2/3` from below must
  have vanishing profile deviation `P` and vanishing normalized difference
  defect `d`.  Here `P` measures deviation from the forced endpoint *and
  middle* profiles, and `d` is the normalized short-distance deficit after
  the endpoints have spent their share, each distance spendable once.
* **Joint 2 (joint count / obstruction).**  No admissible sequence with
  `N → ∞` has `P → 0` and `d → 0` simultaneously.

`P` and `d` are *independent interfaces*: separate functions, both
nonnegative, with no defining equation relating them.  Any hidden
obstruction would have to be smuggled into a definition; the interface
forbids that.  The endpoint counterexample (endpoint alignment alone does
not force a cubic gap; sorted gap matching costs `O(k^(5/2) log^3 k)`, not
`Θ(k^3)`) is exactly why `P` must include the middle: Joint 2 cannot be
proved from endpoints alone, so the middle short-distance count is in the
theorem statement, not in a tactic catalogue.

What is proved here, unconditionally, is the composition and the
qualitative⇔uniform equivalence: Joint 2 holds iff there is a uniform
`δ > 0` such that eventually `P < δ → d ≥ δ` (counterexample sequence at
`δ = 1/(j+1)`), and Joint 1 + Joint 2 imply the target with a fixed `ε`.

What is NOT proved here: Joint 1, Joint 2, and hence the coefficient.
Both joints are explicit hypotheses, visibly open.  No coefficient is
claimed.  This is a conditional reduction / spec, internal research,
not a submission-ready result.
-/

open Filter Topology

namespace TwoJoint

/-! ## The abstract compression

`P ≥ 0` is a profile deviation, `d ≥ 0` a normalized defect, both
functions on an index type with a size `N → ∞`.  They are independent:
nothing in this section relates them. -/

variable {ι : Type*} (size : ι → ℕ) (P d : ι → ℝ)

/-- Qualitative joint saturation impossibility: no sequence with size
tending to infinity makes both `P` and `d` vanish. -/
def NoJointSaturation : Prop :=
  ∀ seq : ℕ → ι, Tendsto (size ∘ seq) atTop atTop →
    ¬ (Tendsto (P ∘ seq) atTop (𝓝 0) ∧ Tendsto (d ∘ seq) atTop (𝓝 0))

/-- Uniform defect: one fixed `δ > 0` works for all large indices. -/
def UniformDefect : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ x : ι, N₀ ≤ size x → P x < δ → δ ≤ d x

/-- **The compression lemma.**  Qualitative joint saturation
impossibility is equivalent to a uniform positive defect.  The forward
direction is the counterexample sequence at `δ = 1/(j+1)`, `N₀ = j`:
if no uniform `δ` exists, those choices produce a sequence with
`P → 0` and `d → 0` by squeezing. -/
theorem noJointSaturation_iff_uniformDefect
    (hP : ∀ x, 0 ≤ P x) (hd : ∀ x, 0 ≤ d x) :
    NoJointSaturation size P d ↔ UniformDefect size P d := by
  constructor
  · intro h
    by_contra hcon
    -- No uniform δ: at δ = 1/(j+1), N₀ = j there is a counterexample.
    have hex : ∀ j : ℕ, ∃ x : ι, j ≤ size x ∧
        P x < 1 / (j + 1 : ℝ) ∧ d x < 1 / (j + 1 : ℝ) := by
      intro j
      by_contra hj
      push Not at hj
      exact hcon ⟨1 / (j + 1 : ℝ), by positivity, j,
        fun x hx hPx => hj x hx hPx⟩
    choose seq hsize hPseq hdseq using hex
    apply h seq
    · -- size ∘ seq → ∞ since size (seq j) ≥ j.
      rw [tendsto_atTop]
      intro b
      filter_upwards [eventually_ge_atTop b] with j hj
      exact le_trans hj (hsize j)
    · constructor <;> refine squeeze_zero (fun j => ?_) (fun j => ?_)
        tendsto_one_div_add_atTop_nhds_zero_nat
      · exact hP _
      · exact le_of_lt (hPseq j)
      · exact hd _
      · exact le_of_lt (hdseq j)
  · rintro ⟨δ, hδ, N₀, hδ'⟩ seq hsize ⟨hP0, hd0⟩
    have h1 : ∀ᶠ j in atTop, N₀ ≤ size (seq j) :=
      (tendsto_atTop.1 hsize) N₀
    have h2 : ∀ᶠ j in atTop, P (seq j) < δ :=
      (tendsto_order.1 hP0).2 δ hδ
    have h3 : ∀ᶠ j in atTop, d (seq j) < δ :=
      (tendsto_order.1 hd0).2 δ hδ
    obtain ⟨j, hj1, hj2, hj3⟩ := (h1.and (h2.and h3)).exists
    exact absurd (hδ' (seq j) hj1 hj2) (not_le_of_gt hj3)

/-! ## Sidon instantiation: same normalization as `UniformCeilingGap`

`ceiling`, `scale`, `score`, `Admissible`, `Target` are copied verbatim
in meaning from `research/fang-ownership/UniformCeilingGap.lean` so the
two joints and the target share one normalization. -/

noncomputable def ceiling : ℝ := 2 * Real.sqrt 2 / 3
noncomputable def scale (N : ℕ) : ℝ := (N : ℝ) ^ (4⁻¹ : ℝ)
noncomputable def score (N : ℕ) (A : Finset ℕ) : ℝ :=
  ((A.card : ℝ) - Real.sqrt N) / scale N

def Admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ IsSidon (A : Set ℕ)

/-- The pinned target: one fixed `ε > 0` below the ceiling, eventually.
This is what Joint 1 + Joint 2 would prove; it is not proved here. -/
def Target : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
    Admissible N A →
      (A.card : ℝ) ≤ Real.sqrt N + (ceiling - ε) * scale N

variable (P d : ℕ → Finset ℕ → ℝ)

/-- **Joint 1 (open).**  Approaching the ceiling from below at rate
`1/(j+1)` forces the endpoint+middle profile (`P → 0`) and vanishing
normalized short-distance defect (`d → 0`).  `P` must see the middle:
the endpoint counterexample rules out an endpoints-only `P`. -/
def Joint1 : Prop :=
  ∀ (Ns : ℕ → ℕ) (As : ℕ → Finset ℕ),
    (∀ j : ℕ, Admissible (Ns j) (As j)) →
    Tendsto Ns atTop atTop →
    (∀ j : ℕ, ceiling - 1 / (j + 1 : ℝ) < score (Ns j) (As j)) →
    Tendsto (fun j => P (Ns j) (As j)) atTop (𝓝 0) ∧
    Tendsto (fun j => d (Ns j) (As j)) atTop (𝓝 0)

/-- **Joint 2 (open).**  No admissible sequence with `N → ∞` saturates
both joints: the middle short distances the endpoints have not spent,
each spendable once, force a positive normalized defect whenever the
profile is forced.  Stated qualitatively; the uniform form is
`uniformDefect_of_joint2` below. -/
def Joint2 : Prop :=
  ∀ (Ns : ℕ → ℕ) (As : ℕ → Finset ℕ),
    (∀ j : ℕ, Admissible (Ns j) (As j)) →
    Tendsto Ns atTop atTop →
    ¬ (Tendsto (fun j => P (Ns j) (As j)) atTop (𝓝 0) ∧
       Tendsto (fun j => d (Ns j) (As j)) atTop (𝓝 0))

/-- Joint 2 in uniform form: one fixed `δ > 0`, eventually
`P < δ → d ≥ δ`, on the admissible domain.  This is the abstract
compression lemma applied to the admissible subtype; `P` and `d` enter
as independent interfaces. -/
theorem uniformDefect_of_joint2
    (hP : ∀ N A, Admissible N A → 0 ≤ P N A)
    (hd : ∀ N A, Admissible N A → 0 ≤ d N A)
    (h2 : Joint2 P d) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A : Finset ℕ,
      Admissible N A → P N A < δ → δ ≤ d N A := by
  have h := (noJointSaturation_iff_uniformDefect
    (fun x : {x : ℕ × Finset ℕ // Admissible x.1 x.2} => x.1.1)
    (fun x => P x.1.1 x.1.2) (fun x => d x.1.1 x.1.2)
    (fun x => hP _ _ x.2) (fun x => hd _ _ x.2)).1
  have hsat : NoJointSaturation
      (fun x : {x : ℕ × Finset ℕ // Admissible x.1 x.2} => x.1.1)
      (fun x => P x.1.1 x.1.2) (fun x => d x.1.1 x.1.2) := by
    intro seq hsize hlim
    exact h2 (fun j => (seq j).1.1) (fun j => (seq j).1.2)
      (fun j => (seq j).2) hsize hlim
  obtain ⟨δ, hδ, N₀, hδ'⟩ := h hsat
  exact ⟨δ, hδ, N₀, fun N hN A hA hPA =>
    hδ' ⟨(N, A), hA⟩ hN hPA⟩

/-- **Composition (conditional, labeled).**  Joint 1 + Joint 2 imply the
target with one fixed `ε > 0`.  Proof is the counterexample sequence:
if no fixed `ε` works, `ε = 1/(j+1)`, `N₀ = j` give admissible sets
approaching the ceiling, Joint 1 forces `P, d → 0`, and Joint 2 forbids
exactly that.  Neither joint is proved here; no coefficient is claimed
until both are. -/
theorem target_of_joints (h1 : Joint1 P d) (h2 : Joint2 P d) : Target := by
  by_contra hcon
  have hex : ∀ j : ℕ, ∃ N : ℕ, ∃ A : Finset ℕ, j + 1 ≤ N ∧ Admissible N A ∧
      ceiling - 1 / (j + 1 : ℝ) < score N A := by
    intro j
    by_contra hj
    push Not at hj
    apply hcon
    refine ⟨1 / (j + 1 : ℝ), by positivity, j + 1, fun N hN A hA => ?_⟩
    have hscore := hj N A hN hA
    -- score ≤ ceiling − 1/(j+1) unfolds to the target inequality at ε.
    have hscale : 0 < scale N := by
      unfold scale
      apply Real.rpow_pos_of_pos
      exact_mod_cast (by omega : 0 < N)
    unfold score at hscore
    rw [div_le_iff₀ hscale] at hscore
    linarith
  choose Ns As hNsize hAdm hscore using hex
  have hNlim : Tendsto Ns atTop atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop b] with j hj
    exact le_trans hj (le_trans (Nat.le_succ j) (hNsize j))
  exact h2 Ns As hAdm hNlim (h1 Ns As hAdm hNlim hscore)

#print axioms noJointSaturation_iff_uniformDefect
#print axioms uniformDefect_of_joint2
#print axioms target_of_joints

end TwoJoint
