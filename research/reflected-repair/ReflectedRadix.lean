import Mathlib

open scoped BigOperators

namespace ReflectedRepair

/-- A fixed balanced radix for integer certificates. -/
def radix {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ i, v i * 5^i.val

/-- Base five has no nonzero integer relation with each signed digit
strictly smaller than five in magnitude. The proof peels the constant
digit by exact divisibility, rather than computing huge powers. -/
theorem radix_zero {n : ℕ} (v : Fin n → ℤ)
    (hb : ∀ i, |v i| < 5) (hz : radix v = 0) : ∀ i, v i = 0 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    unfold radix at hz
    rw [Fin.sum_univ_succ] at hz
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, ←mul_assoc,
      ←Finset.sum_mul] at hz
    have hsmall := abs_lt.mp (hb 0)
    have h₀ : v 0=0 := by omega
    rw [h₀,zero_add] at hz
    have htail : radix (fun i : Fin n => v i.succ) = 0 := by
      change (∑ i : Fin n, v i.succ * 5^i.val) = 0
      omega
    have hi := ih (fun i : Fin n => v i.succ) (fun i => hb i.succ) htail
    intro i
    exact Fin.cases h₀ (fun j => hi j) i

/-- Equality of encodings of two nearby integer vectors implies equality
of every coordinate. -/
theorem radix_eq_of_small_diff {n : ℕ} (a b : Fin n → ℤ)
    (hb : ∀ i, |a i-b i|<5) (he : radix a=radix b) : a=b := by
  have hzero : radix (fun i => a i-b i)=0 := by
    unfold radix at he ⊢
    simp only [sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr he
  funext i
  exact sub_eq_zero.mp (radix_zero _ hb hzero i)

/-- Generic four-mark short relation transfer. Each of the four
coefficients is in {-1,0,1}. This preserves both two-versus-two and
three-versus-one signed relations under radix projection. -/
theorem radix_four_relation {n : ℕ} (a b c d : Fin n → ℤ)
    (ha : ∀ i, |a i|≤1) (hb : ∀ i, |b i|≤1)
    (hc : ∀ i, |c i|≤1) (hd : ∀ i, |d i|≤1)
    (sa sb sc sd : ℤ) (hsa : |sa|≤1) (hsb : |sb|≤1)
    (hsc : |sc|≤1) (hsd : |sd|≤1)
    (he : sa*radix a+sb*radix b+sc*radix c+sd*radix d=0) :
    ∀ i, sa*a i+sb*b i+sc*c i+sd*d i=0 := by
  let v : Fin n → ℤ := fun i => sa*a i+sb*b i+sc*c i+sd*d i
  have hbound : ∀ i, |v i|<5 := by
    intro i
    have h1 : |sa*a i|≤1 := by rw [abs_mul]; exact (show |sa| * |a i| ≤ 1*1 from mul_le_mul hsa (ha i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 : |sb*b i|≤1 := by rw [abs_mul]; exact (show |sb| * |b i| ≤ 1*1 from mul_le_mul hsb (hb i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h3 : |sc*c i|≤1 := by rw [abs_mul]; exact (show |sc| * |c i| ≤ 1*1 from mul_le_mul hsc (hc i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h4 : |sd*d i|≤1 := by rw [abs_mul]; exact (show |sd| * |d i| ≤ 1*1 from mul_le_mul hsd (hd i) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h1' := abs_le.mp h1
    have h2' := abs_le.mp h2
    have h3' := abs_le.mp h3
    have h4' := abs_le.mp h4
    unfold v
    exact abs_lt.mpr ⟨by omega,by omega⟩
  have hz : radix v=0 := by
    unfold radix v
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ←Finset.mul_sum]
    exact he
  exact radix_zero v hbound hz

/-- The key free-lattice relation invariant. Auxiliary marks for a pair
P have coefficients +e_P and -e_P-e_i-e_j. Zero pair coordinates force
equal signed multiplicities, and zero base coordinates force their
incidence sums. Hence total signed multiplicity is divisible by four. -/
theorem relation_charge {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (pair : ι → Finset α) (hpair : ∀ P,(pair P).card=2)
    (base : α → ℤ) (plus minus : ι → ℤ) (haux : ∀ P, plus P=minus P)
    (hbase : ∀ i, base i=∑ P, if i∈pair P then minus P else 0) :
    (∑ i, base i)+(∑ P, plus P)+(∑ P,minus P)=4*(∑ P,minus P) := by
  classical
  have he : (∑ i,base i)=2*(∑ P,minus P) := by
    simp only [hbase]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro P _
    rw [← Finset.sum_filter]
    have hfilter : (Finset.univ.filter (fun i => i∈pair P)) = pair P := by
      ext i
      simp
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, hpair]
    norm_num
  have hplus : (∑ P,plus P) = ∑ P,minus P :=
    Finset.sum_congr rfl (fun P _ => haux P)
  rw [he,hplus]
  ring

/-- This immediately excludes a signed relation with total coefficient
sum two, including one-versus-three and two-versus-zero collisions. -/
theorem no_weight_two_relation {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] (pair : ι → Finset α) (hpair : ∀ P,(pair P).card=2)
    (base : α → ℤ) (plus minus : ι → ℤ) (haux : ∀ P, plus P=minus P)
    (hbase : ∀ i, base i=∑ P, if i∈pair P then minus P else 0) :
    (∑ i, base i)+(∑ P, plus P)+(∑ P,minus P) ≠ 2 := by
  intro h
  have he := relation_charge pair hpair base plus minus haux hbase
  omega

end ReflectedRepair

#print axioms ReflectedRepair.radix_zero
#print axioms ReflectedRepair.radix_eq_of_small_diff
#print axioms ReflectedRepair.radix_four_relation

#print axioms ReflectedRepair.relation_charge
#print axioms ReflectedRepair.no_weight_two_relation
