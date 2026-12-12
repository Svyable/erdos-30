import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Ring.Abs

set_option linter.style.haveILetI false

/-!
Finite core for the two-block quadratic-ruler endpoint counterexample.

The signed quadratic ruler is
`x(t) = 2p * (t^2 mod p) + t` for `2|t| < p`.
Its pair sums determine the unordered pair `{a, b}`.  Taking `t > 0`
gives the left block and `t < 0` gives the reflected-low-digit block.
A sufficiently separated translate of the second block preserves the
Sidon property; that separation step is also proved here.

This file does not formalize the analytic sorted-matching bound
(quadratic-residue discrepancy via Gauss sums / Pólya–Vinogradov),
which is audited in the accompanying README.
-/

namespace EndpointCounterexample

/-- Pair-sum (Sidon / B₂) property for a finite set of integers. -/
def IsSidon (S : Finset ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- The signed Erdős–Turán quadratic ruler, transposed encoding. -/
def quadRuler (p : ℕ) (t : ℤ) : ℤ :=
  2 * (p : ℤ) * (t ^ 2 % (p : ℤ)) + t

private lemma eq_of_dvd_sub_of_abs_lt {p : ℕ} {a b : ℤ}
    (hdiv : (p : ℤ) ∣ b - a) (hlt : |b - a| < (p : ℤ)) : a = b := by
  by_contra hne
  have hsub : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨q, hq⟩ := hdiv
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hq
    exact hsub hq
  have hppos : (0 : ℤ) < (p : ℤ) := lt_of_le_of_lt (abs_nonneg _) hlt
  have hge : (p : ℤ) ≤ |b - a| := by
    rw [hq, abs_mul, abs_of_pos hppos]
    nlinarith [Int.one_le_abs hq0, hppos]
  linarith

/-- Pair sums of the signed quadratic ruler determine the unordered pair.
This is the finite algebraic core: the quotient/remainder split at `2p`
recovers `a + b` and `(a² mod p) + (b² mod p)`; reducing the latter
modulo `p` gives `a² + b²`, hence `{a, b}` are the two roots of one
quadratic over `ZMod p`, and the range `2|t| < p` lifts the congruence
back to equality over `ℤ`. -/
theorem quadRuler_pair_sum {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    {a b c d : ℤ}
    (ha : 2 * |a| < (p : ℤ)) (hb : 2 * |b| < (p : ℤ))
    (hc : 2 * |c| < (p : ℤ)) (hd : 2 * |d| < (p : ℤ))
    (h : quadRuler p a + quadRuler p b = quadRuler p c + quadRuler p d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hppos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  -- Bounds for the two index sums.
  have hab : |a + b| < (p : ℤ) := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ < (p : ℤ) := by linarith
  have hcd : |c + d| < (p : ℤ) := by
    calc |c + d| ≤ |c| + |d| := abs_add_le c d
      _ < (p : ℤ) := by linarith
  -- Quotient/remainder split at `2p`.
  set X : ℤ := (a ^ 2 % (p : ℤ)) + (b ^ 2 % (p : ℤ)) with hX
  set Y : ℤ := (c ^ 2 % (p : ℤ)) + (d ^ 2 % (p : ℤ)) with hY
  have hsplit : 2 * (p : ℤ) * (X - Y) = (c + d) - (a + b) := by
    simp only [quadRuler] at h
    linarith
  have hXY : X = Y := by
    by_contra hne
    have hdiff : X - Y ≠ 0 := sub_ne_zero.mpr hne
    have hge : 2 * (p : ℤ) ≤ |2 * (p : ℤ) * (X - Y)| := by
      have h1 : (1 : ℤ) ≤ |X - Y| := Int.one_le_abs hdiff
      rw [abs_mul, abs_mul]
      have : |(2 : ℤ)| = 2 := by norm_num
      rw [this, abs_of_pos hppos]
      nlinarith
    have hlt : |(c + d) - (a + b)| < 2 * (p : ℤ) := by
      calc |(c + d) - (a + b)| ≤ |c + d| + |a + b| := by
            have h := abs_add_le (c + d) (-(a + b))
            rw [show (c + d) + (-(a + b)) = (c + d) - (a + b) by ring,
              abs_neg] at h
            exact h
        _ < 2 * (p : ℤ) := by linarith
    rw [hsplit] at hge
    linarith
  have hsum : a + b = c + d := by
    have : (c + d) - (a + b) = 0 := by rw [← hsplit, hXY]; ring
    linarith
  -- Reduce the residue-sum equality modulo `p`.
  letI : Fact p.Prime := ⟨hp⟩
  have hcast : ∀ t : ℤ, ((t ^ 2 % (p : ℤ) : ℤ) : ZMod p) = (t : ZMod p) ^ 2 := by
    intro t
    simp
  have hsq : (a : ZMod p) ^ 2 + (b : ZMod p) ^ 2
      = (c : ZMod p) ^ 2 + (d : ZMod p) ^ 2 := by
    have h2 : ((X : ℤ) : ZMod p) = ((Y : ℤ) : ZMod p) := by rw [hXY]
    simp only [hX, hY, Int.cast_add, hcast] at h2
    exact h2
  have hsum' : (a : ZMod p) + (b : ZMod p) = (c : ZMod p) + (d : ZMod p) := by
    have := congrArg (fun z : ℤ => (z : ZMod p)) hsum
    simpa using this
  -- Hence `2 (c - a) (c - b) = 0` in `ZMod p`, and `2 ≠ 0` there.
  have hfactor : 2 * ((c : ZMod p) - a) * ((c : ZMod p) - b) = 0 := by
    have hd' : (d : ZMod p) = (a : ZMod p) + (b : ZMod p) - (c : ZMod p) := by
      linear_combination -hsum'
    rw [hd'] at hsq
    linear_combination -hsq
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h20
    have hdvd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h20)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    have : p = 2 := by
      have := hp.two_le
      omega
    exact hp2 this
  have hroot : ((c : ZMod p) - a) * ((c : ZMod p) - b) = 0 := by
    rcases mul_eq_zero.mp hfactor with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' h2ne
      · rw [h'']; ring
    · rw [h']; ring
  rcases mul_eq_zero.mp hroot with h' | h'
  · left
    have hca : (c : ZMod p) = (a : ZMod p) := by linear_combination h'
    have hdiv : (p : ℤ) ∣ a - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination -hca
    have hlt : |a - c| < (p : ℤ) := by
      calc |a - c| ≤ |a| + |c| := by
            have := abs_add_le a (-c)
            simpa [sub_eq_add_neg] using this
        _ < (p : ℤ) := by linarith
    have hac : a = c := (eq_of_dvd_sub_of_abs_lt hdiv hlt).symm
    constructor
    · exact hac
    · linarith
  · right
    have hcb : (c : ZMod p) = (b : ZMod p) := by linear_combination h'
    have hdiv : (p : ℤ) ∣ b - c := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      linear_combination -hcb
    have hlt : |b - c| < (p : ℤ) := by
      calc |b - c| ≤ |b| + |c| := by
            have := abs_add_le b (-c)
            simpa [sub_eq_add_neg] using this
        _ < (p : ℤ) := by linarith
    have hbc : b = c := (eq_of_dvd_sub_of_abs_lt hdiv hlt).symm
    constructor
    · linarith
    · exact hbc

/-- Translating one block of a Sidon union far enough away preserves
the Sidon property.  Here both blocks lie in `[0, M]`, are disjoint,
their union is Sidon, and the translate is by `C > 2M`, so the three
pair-sum ranges `A+A`, `A+(B+C)`, `(B+C)+(B+C)` are disjoint. -/
theorem sidon_union_translate {A B : Finset ℤ} {M C : ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a ∧ a ≤ M)
    (hB : ∀ b ∈ B, 0 ≤ b ∧ b ≤ M)
    (hdisj : Disjoint A B)
    (hS : IsSidon (A ∪ B))
    (hC : 2 * M < C) :
    IsSidon (A ∪ B.image (· + C)) := by
  intro x hx y hy z hz w hw hsum
  -- Classify each element by its untranslated representative and a
  -- status `n ∈ {0, 1}`: `n = 0` means left block, `n = 1` means
  -- translated right block.  Status determines block membership.
  have key : ∀ u ∈ A ∪ B.image (· + C), ∃ u₀ ∈ A ∪ B, ∃ n : ℤ,
      (n = 0 ∨ n = 1) ∧ u = u₀ + n * C ∧
      (n = 0 → u₀ ∈ A) ∧ (n = 1 → u₀ ∈ B) := by
    intro u hu
    simp only [Finset.mem_union, Finset.mem_image] at hu
    rcases hu with hu | ⟨b, hb, rfl⟩
    · exact ⟨u, Finset.mem_union_left B hu, 0, Or.inl rfl, by ring,
        fun _ => hu, fun h => by norm_num at h⟩
    · exact ⟨b, Finset.mem_union_right A hb, 1, Or.inr rfl, by ring,
        fun h => by norm_num at h, fun _ => hb⟩
  obtain ⟨x₀, hx₀, nx, hnx, rfl, hxA, hxB⟩ := key x hx
  obtain ⟨y₀, hy₀, ny, hny, rfl, hyA, hyB⟩ := key y hy
  obtain ⟨z₀, hz₀, nz, hnz, rfl, hzA, hzB⟩ := key z hz
  obtain ⟨w₀, hw₀, nw, hnw, rfl, hwA, hwB⟩ := key w hw
  have hbound : ∀ u₀ ∈ A ∪ B, 0 ≤ u₀ ∧ u₀ ≤ M := by
    intro u₀ hu₀
    rcases Finset.mem_union.mp hu₀ with h | h
    · exact hA u₀ h
    · exact hB u₀ h
  have hbx := hbound x₀ hx₀
  have hby := hbound y₀ hy₀
  have hbz := hbound z₀ hz₀
  have hbw := hbound w₀ hw₀
  have hM : 0 ≤ M := le_trans hbx.1 hbx.2
  have hCpos : 0 < C := by linarith
  -- The number of translated summands is determined by the sum range:
  -- representative sums lie in `[0, 2M]` and `C > 2M`.
  have hcount : nx + ny = nz + nw := by
    by_contra hne
    have hdiff : ((nx + ny) - (nz + nw)) * C
        = (z₀ + w₀) - (x₀ + y₀) := by linarith
    have hge : C ≤ |((nx + ny) - (nz + nw)) * C| := by
      rw [abs_mul, abs_of_pos hCpos]
      have h1 : (1 : ℤ) ≤ |(nx + ny) - (nz + nw)| :=
        Int.one_le_abs (sub_ne_zero.mpr hne)
      calc C = 1 * C := (one_mul C).symm
        _ ≤ |(nx + ny) - (nz + nw)| * C :=
            mul_le_mul_of_nonneg_right h1 hCpos.le
    have hlt : |(z₀ + w₀) - (x₀ + y₀)| ≤ 2 * M := by
      rw [abs_le]
      constructor <;> linarith
    rw [hdiff] at hge
    linarith
  have hrep : x₀ + y₀ = z₀ + w₀ := by linear_combination hsum - C * hcount
  -- Equal representatives cannot carry different statuses: that would
  -- put the representative in both `A` and `B`.
  have hstatus : ∀ (u₀ : ℤ) (n m : ℤ),
      (n = 0 ∨ n = 1) → (m = 0 ∨ m = 1) →
      (n = 0 → u₀ ∈ A) → (n = 1 → u₀ ∈ B) →
      (m = 0 → u₀ ∈ A) → (m = 1 → u₀ ∈ B) → n = m := by
    intro u₀ n m hn hm hnA hnB hmA hmB
    rcases hn with rfl | rfl <;> rcases hm with rfl | rfl
    · rfl
    · exfalso
      exact Finset.disjoint_left.mp hdisj (hnA rfl) (hmB rfl)
    · exfalso
      exact Finset.disjoint_left.mp hdisj (hmA rfl) (hnB rfl)
    · rfl
  rcases hS x₀ hx₀ y₀ hy₀ z₀ hz₀ w₀ hw₀ hrep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    have h1 : nx = nz := hstatus x₀ nx nz hnx hnz hxA hxB hzA hzB
    have h2 : ny = nw := hstatus y₀ ny nw hny hnw hyA hyB hwA hwB
    exact ⟨by rw [h1], by rw [h2]⟩
  · right
    have h1 : nx = nw := hstatus x₀ nx nw hnx hnw hxA hxB hwA hwB
    have h2 : ny = nz := hstatus y₀ ny nz hny hnz hyA hyB hzA hzB
    exact ⟨by rw [h1], by rw [h2]⟩

end EndpointCounterexample

#print axioms EndpointCounterexample.quadRuler_pair_sum
#print axioms EndpointCounterexample.sidon_union_translate
