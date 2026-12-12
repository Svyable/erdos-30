import Mathlib.Tactic

/-!
# Reflected integer weighted-Gershgorin checker (Erdős #153 closure)

The checker itself uses only core Lean (`Int`, `List`, `Bool`, kernel
`decide`): no rationals, so it avoids the `Rat` irreducibility trap that
blocks kernel evaluation of rational certificates.  Vendor data enters as
an integer matrix `A : Fin n → Fin n → ℤ` and positive integer weights
`w : Fin n → ℤ` (scale rational certificate data by a common denominator;
weighted diagonal dominance is invariant under positive row scaling of
the whole matrix).  `gershgorinCheck A w = true` is then *reflected*:
`gershgorinCheck_sound` proves the real quadratic form is positive
definite.  Mathlib is used only for that soundness proof, never by the
checker computation.

Status labels: checker + soundness + controls below are PURE Lean.
Bendkule's degree-120 matrices are NOT vendored in this repo (data not
available to this pass; Sven's replay is reported, not reproduced), so
no statement here certifies those matrices.  When the data lands, the
closure is one `by decide` / `by native_decide`-free kernel check per
block feeding `gershgorinCheck_sound`.
-/

namespace Erdos153Gershgorin

open Finset

/-- Integer weighted-Gershgorin margin of row `i`:
`A i i * w i - ∑_{j ≠ i} |A i j| * w j`, as a core-computable list sum. -/
def marginInt {n : ℕ} (A : Fin n → Fin n → ℤ) (w : Fin n → ℤ) (i : Fin n) : ℤ :=
  A i i * w i -
    (((List.finRange n).filter (fun j => j != i)).map
      (fun j => |A i j| * w j)).sum

/-- Symmetry check, core-computable. -/
def symmetricCheck {n : ℕ} (A : Fin n → Fin n → ℤ) : Bool :=
  (List.finRange n).all fun i =>
    (List.finRange n).all fun j => A i j == A j i

/-- The reflected checker: positive weights, symmetric, every integer
margin strictly positive.  Pure `Bool` computation on integers. -/
def gershgorinCheck {n : ℕ} (A : Fin n → Fin n → ℤ) (w : Fin n → ℤ) : Bool :=
  symmetricCheck A &&
  (List.finRange n).all fun i => (0 < w i) && (0 < marginInt A w i)

/-! ## Controls (kernel `decide`, no axioms beyond the kernel)

Positive control passes; falsifier (off-diagonal too large) and the
boundary case (margin exactly `0`, strictness is load-bearing) and a
zero weight and an asymmetric matrix are all rejected. -/

def posA : Fin 3 → Fin 3 → ℤ := ![![10, 1, -1], ![1, 9, 2], ![-1, 2, 11]]
def posW : Fin 3 → ℤ := ![1, 2, 1]

theorem control_positive : gershgorinCheck posA posW = true := by decide

def falsA : Fin 2 → Fin 2 → ℤ := ![![1, 5], ![5, 1]]
theorem control_falsifier : gershgorinCheck falsA ![1, 1] = false := by decide

/-- Boundary: margins exactly `0` must NOT pass (only PSD, not PD). -/
def boundA : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![1, 1]]
theorem control_boundary_zero_margin :
    gershgorinCheck boundA ![1, 1] = false := by decide

theorem control_zero_weight : gershgorinCheck posA ![1, 0, 1] = false := by decide

def asymA : Fin 2 → Fin 2 → ℤ := ![![10, 1], ![2, 10]]
theorem control_asymmetric : gershgorinCheck asymA ![1, 1] = false := by decide

/-! ## Soundness -/

/-- List-fold margin equals the Finset-sum margin over `ℤ`. -/
theorem marginInt_eq {n : ℕ} (A : Fin n → Fin n → ℤ) (w : Fin n → ℤ)
    (i : Fin n) :
    marginInt A w i =
      A i i * w i - ∑ j ∈ Finset.univ \ {i}, |A i j| * w j := by
  unfold marginInt
  congr 1
  rw [Finset.sdiff_singleton_eq_erase, ← Finset.filter_ne', Finset.sum_filter, Fin.sum_univ_def]
  have key : ∀ l : List (Fin n),
      ((l.filter (fun j => j != i)).map (fun j => |A i j| * w j)).sum
        = (l.map (fun j => if j ≠ i then |A i j| * w j else 0)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : a = i
      · subst h
        simp [ih]
      · have hb : (a != i) = true := by simp [bne, h]
        have hite : (if a ≠ i then |A i a| * w a else 0)
            = |A i a| * w a := by simp [h]
        simp only [List.filter_cons, hb, ite_true, List.map_cons,
          List.sum_cons, hite, ih]
  exact key (List.finRange n)

/-- Weighted AM–GM step: `|xᵢxⱼ| ≤ (wⱼ/2wᵢ)xᵢ² + (wᵢ/2wⱼ)xⱼ²`. -/
theorem abs_mul_le_weighted {wi wj xi xj : ℝ} (hwi : 0 < wi) (hwj : 0 < wj) :
    |xi * xj| ≤ wj / (2 * wi) * xi ^ 2 + wi / (2 * wj) * xj ^ 2 := by
  have h1 : 2 * (wi * wj) * |xi * xj| ≤ wj ^ 2 * xi ^ 2 + wi ^ 2 * xj ^ 2 := by
    rw [abs_mul]
    nlinarith [sq_nonneg (wj * |xi| - wi * |xj|), sq_abs xi, sq_abs xj,
      abs_nonneg xi, abs_nonneg xj, mul_pos hwi hwj]
  have heq : wj / (2 * wi) * xi ^ 2 + wi / (2 * wj) * xj ^ 2
      = (wj ^ 2 * xi ^ 2 + wi ^ 2 * xj ^ 2) / (2 * wi * wj) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity : (0:ℝ) < 2 * wi * wj)]
  nlinarith [h1]

/-- Real weighted Gershgorin ⇒ positive definite quadratic form.
Proof: weighted AM–GM bounds every off-diagonal term by half the
row margin budget of each endpoint; symmetry makes the two halves
reassemble into the full margin budget. -/
theorem quadForm_pos_of_margins {n : ℕ} (A : Fin n → Fin n → ℝ)
    (w : Fin n → ℝ) (hsymm : ∀ i j, A i j = A j i)
    (hw : ∀ i, 0 < w i)
    (hmargin : ∀ i, ∑ j ∈ Finset.univ \ {i}, |A i j| * w j < A i i * w i)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * A i j := by
  -- margin per unit weight
  set m : Fin n → ℝ := fun i =>
    A i i - (∑ j ∈ Finset.univ \ {i}, |A i j| * w j) / w i with hm
  have hmpos : ∀ i, 0 < m i := by
    intro i
    have h := (div_lt_iff₀ (hw i)).mpr (hmargin i)
    simp only [hm]
    linarith
  -- off-diagonal budget inequality (★)
  have hstar : ∑ i, ∑ j ∈ Finset.univ \ {i}, -(x i * x j * A i j)
      ≤ ∑ i, ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j) / w i) * (x i) ^ 2 := by
    have hterm : ∀ i j : Fin n, -(x i * x j * A i j)
        ≤ |A i j| * (w j / (2 * w i) * (x i) ^ 2
            + w i / (2 * w j) * (x j) ^ 2) := by
      intro i j
      have h1 : -(x i * x j * A i j) ≤ |A i j| * |x i * x j| := by
        calc -(x i * x j * A i j) ≤ |x i * x j * A i j| := neg_le_abs _
          _ = |A i j| * |x i * x j| := by rw [abs_mul, abs_mul]; ring
      exact le_trans h1 (mul_le_mul_of_nonneg_left
        (abs_mul_le_weighted (hw i) (hw j)) (abs_nonneg _))
    -- sum of the AM-GM bounds equals the margin budget
    have hsum : ∑ i, ∑ j ∈ Finset.univ \ {i},
          |A i j| * (w j / (2 * w i) * (x i) ^ 2
            + w i / (2 * w j) * (x j) ^ 2)
        = ∑ i, ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j) / w i)
            * (x i) ^ 2 := by
      have hsplit : ∀ i : Fin n, ∑ j ∈ Finset.univ \ {i},
            |A i j| * (w j / (2 * w i) * (x i) ^ 2
              + w i / (2 * w j) * (x j) ^ 2)
          = (∑ j ∈ Finset.univ \ {i}, |A i j| * (w j / (2 * w i) * (x i) ^ 2))
            + ∑ j ∈ Finset.univ \ {i},
              |A i j| * (w i / (2 * w j) * (x j) ^ 2) := by
        intro i
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib]
      -- first half
      have hfirst : ∑ i, ∑ j ∈ Finset.univ \ {i},
            |A i j| * (w j / (2 * w i) * (x i) ^ 2)
          = (1 / 2) * ∑ i, ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j)
              / w i) * (x i) ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_congr rfl (g := fun j =>
          (|A i j| * w j) * ((x i) ^ 2 / (2 * w i)))
          (fun j _ => by field_simp), ← Finset.sum_mul]
        field_simp
      -- second half equals first by symmetry (swap summation order)
      have hsecond : ∑ i, ∑ j ∈ Finset.univ \ {i},
            |A i j| * (w i / (2 * w j) * (x j) ^ 2)
          = ∑ i, ∑ j ∈ Finset.univ \ {i},
            |A i j| * (w j / (2 * w i) * (x i) ^ 2) := by
        have hconv : ∀ (F : Fin n → Fin n → ℝ) (i : Fin n),
            ∑ j ∈ Finset.univ \ {i}, F i j
              = ∑ j, if j ≠ i then F i j else 0 := by
          intro F i
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          congr 1
          ext j
          simp [Finset.mem_filter, Finset.mem_sdiff]
        calc ∑ i, ∑ j ∈ Finset.univ \ {i},
                |A i j| * (w i / (2 * w j) * (x j) ^ 2)
            = ∑ i, ∑ j, if j ≠ i then
                |A i j| * (w i / (2 * w j) * (x j) ^ 2) else 0 :=
              Finset.sum_congr rfl (fun i _ => hconv (fun i j =>
                |A i j| * (w i / (2 * w j) * (x j) ^ 2)) i)
          _ = ∑ j, ∑ i, if j ≠ i then
                |A i j| * (w i / (2 * w j) * (x j) ^ 2) else 0 :=
              Finset.sum_comm
          _ = ∑ j, ∑ i ∈ Finset.univ \ {j},
                |A j i| * (w i / (2 * w j) * (x j) ^ 2) := by
              apply Finset.sum_congr rfl
              intro j _
              calc (∑ i, if j ≠ i then
                      |A i j| * (w i / (2 * w j) * (x j) ^ 2) else 0)
                  = ∑ i, if i ≠ j then
                      |A j i| * (w i / (2 * w j) * (x j) ^ 2) else 0 := by
                    apply Finset.sum_congr rfl
                    intro i _
                    by_cases h : i = j
                    · subst h; simp
                    · simp [h, Ne.symm h, hsymm i j]
                _ = ∑ i ∈ Finset.univ \ {j},
                      |A j i| * (w i / (2 * w j) * (x j) ^ 2) :=
                    (hconv (fun j i =>
                      |A j i| * (w i / (2 * w j) * (x j) ^ 2)) j).symm
      rw [hsecond, hfirst]
      ring
    calc ∑ i, ∑ j ∈ Finset.univ \ {i}, -(x i * x j * A i j)
        ≤ ∑ i, ∑ j ∈ Finset.univ \ {i},
            |A i j| * (w j / (2 * w i) * (x i) ^ 2
              + w i / (2 * w j) * (x j) ^ 2) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum
            (fun j _ => hterm i j))
      _ = ∑ i, ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j) / w i)
            * (x i) ^ 2 := hsum
  -- assemble: ∑ mᵢxᵢ² ≤ Q and ∑ mᵢxᵢ² > 0
  have hQ : ∑ i, m i * (x i) ^ 2 ≤ ∑ i, ∑ j, x i * x j * A i j := by
    have hdiag : ∑ i, ∑ j, x i * x j * A i j
        = ∑ i, A i i * (x i) ^ 2
          + ∑ i, ∑ j ∈ Finset.univ \ {i}, x i * x j * A i j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have h := Finset.add_sum_erase Finset.univ
        (fun j => x i * x j * A i j) (Finset.mem_univ i)
      rw [← Finset.sdiff_singleton_eq_erase] at h
      have hi : x i * x i * A i i = A i i * (x i) ^ 2 := by ring
      linarith [h]
    have hmexp : ∑ i, m i * (x i) ^ 2
        = ∑ i, A i i * (x i) ^ 2
          - ∑ i, ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j) / w i)
              * (x i) ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [hm]
      ring
    rw [hdiag, hmexp]
    have hneg : ∑ i, ∑ j ∈ Finset.univ \ {i}, x i * x j * A i j
        = -∑ i, ∑ j ∈ Finset.univ \ {i}, -(x i * x j * A i j) := by
      simp [Finset.sum_neg_distrib]
    linarith [hstar]
  have hpos : 0 < ∑ i, m i * (x i) ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h
      have hall : ∀ k, x k = 0 := fun k => by
        by_contra hk
        exact h ⟨k, hk⟩
      exact hx (funext fun k => by simpa using hall k)
    apply Finset.sum_pos' (fun i _ =>
      mul_nonneg (le_of_lt (hmpos i)) (sq_nonneg _))
    exact ⟨k, Finset.mem_univ k,
      mul_pos (hmpos k) (sq_pos_of_ne_zero hk)⟩
  linarith

/-- Reflection: a passing integer checker run certifies positive
definiteness of the real quadratic form.  This is the theorem a
vendored degree-120 block would feed, one `decide` per block. -/
theorem gershgorinCheck_sound {n : ℕ} (A : Fin n → Fin n → ℤ)
    (w : Fin n → ℤ) (hcheck : gershgorinCheck A w = true)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ j, x i * x j * (A i j : ℝ) := by
  unfold gershgorinCheck symmetricCheck at hcheck
  rw [Bool.and_eq_true] at hcheck
  obtain ⟨hsymmCheck, hrowsCheck⟩ := hcheck
  have hsymm : ∀ i j, (A i j : ℝ) = (A j i : ℝ) := by
    intro i j
    have h1 := List.all_eq_true.mp hsymmCheck i (List.mem_finRange i)
    have h2 := List.all_eq_true.mp h1 j (List.mem_finRange j)
    have h3 : A i j = A j i := by simpa using h2
    rw [h3]
  have hrow : ∀ i, decide (0 < w i) = true
      ∧ decide (0 < marginInt A w i) = true := by
    intro i
    have h := List.all_eq_true.mp hrowsCheck i (List.mem_finRange i)
    rwa [Bool.and_eq_true] at h
  have hw : ∀ i, (0:ℝ) < (w i : ℝ) := by
    intro i
    exact_mod_cast (of_decide_eq_true (hrow i).1)
  have hmargin : ∀ i, ∑ j ∈ Finset.univ \ {i}, |(A i j : ℝ)| * (w j : ℝ)
      < (A i i : ℝ) * (w i : ℝ) := by
    intro i
    have hpos : 0 < marginInt A w i := of_decide_eq_true (hrow i).2
    rw [marginInt_eq] at hpos
    have hint : ∑ j ∈ Finset.univ \ {i}, |A i j| * w j < A i i * w i := by
      linarith
    have hcast : ((∑ j ∈ Finset.univ \ {i}, |A i j| * w j : ℤ) : ℝ)
        < ((A i i * w i : ℤ) : ℝ) := by exact_mod_cast hint
    push_cast at hcast
    simpa using hcast
  exact quadForm_pos_of_margins (fun i j => (A i j : ℝ))
    (fun i => (w i : ℝ)) hsymm hw hmargin x hx

#print axioms control_positive
#print axioms control_boundary_zero_margin
#print axioms quadForm_pos_of_margins
#print axioms gershgorinCheck_sound


end Erdos153Gershgorin
