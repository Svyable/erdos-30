import Mathlib

namespace ReflectedRepair

def PairMatch (a b c d : ℤ) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Sidon (A : Set ℤ) : Prop :=
  ∀ ⦃a b c d : ℤ⦄, a ∈ A → b ∈ A → c ∈ A → d ∈ A →
    a + b = c + d → PairMatch a b c d

def reflect (t : ℤ) (I : Set ℤ) : Set ℤ := (fun a => t - a) '' I

def repaired (t : ℤ) (I J : Set ℤ) : Set ℤ := J ∪ reflect t I

private theorem PairMatch.symm' {a b c d : ℤ} (h : PairMatch a b c d) :
    PairMatch c d a b := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁.symm,h₂.symm⟩
  · exact Or.inr ⟨h₂.symm,h₁.symm⟩

private theorem PairMatch.swapLeft {a b c d : ℤ} (h : PairMatch a b c d) :
    PairMatch b a c d := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₂,h₁⟩
  · exact Or.inl ⟨h₂,h₁⟩

private theorem PairMatch.swapRight {a b c d : ℤ} (h : PairMatch a b c d) :
    PairMatch a b d c := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr ⟨h₁,h₂⟩
  · exact Or.inl ⟨h₁,h₂⟩

private theorem PairMatch.mirror {a b c d : ℤ} (h : PairMatch a b c d) (t : ℤ) :
    PairMatch (t-a) (t-b) (t-c) (t-d) := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

/-- Reflection turns any collision with three new marks into one with just
one new mark. The only remaining joint obstructions are shared reflected
indices and collisions between a new-new sum and an old-old sum. -/
theorem repair_iff (t : ℤ) {A I J : Set ℤ}
    (hA : Sidon A) (hI : I ⊆ A) (hJ : J ⊆ A)
    (hsafe : ∀ i ∈ A, Sidon (insert (t-i) A))
    (hdisj : ∀ i ∈ A, t-i ∉ A) :
    Sidon (repaired t I J) ↔
      (∀ i ∈ I, i ∈ J → ∀ k ∈ I, k ∈ J → i = k) ∧
      (∀ i ∈ I, ∀ k ∈ I, ∀ p ∈ J, ∀ q ∈ J, (t-i)+(t-k) ≠ p+q) := by
  constructor
  · intro h
    have nm {i : ℤ} (hi : i ∈ I) : t-i ∈ repaired t I J :=
      Or.inr ⟨i,hi,rfl⟩
    have om {p : ℤ} (hp : p ∈ J) : p ∈ repaired t I J := Or.inl hp
    constructor
    · intro i hi hiJ k hk hkJ
      have he := h (nm hi) (om hiJ) (nm hk) (om hkJ) (by omega)
      rcases he with ⟨_,h₂⟩ | ⟨h₁,_⟩
      · exact h₂
      · exact False.elim (hdisj i (hI hi) (by rw [h₁]; exact hJ hkJ))
    · intro i hi k hk p hp q hq he
      have hm := h (nm hi) (nm hk) (om hp) (om hq) he
      rcases hm with ⟨h₁,_⟩ | ⟨h₁,_⟩
      · exact hdisj i (hI hi) (by rw [h₁]; exact hJ hp)
      · exact hdisj i (hI hi) (by rw [h₁]; exact hJ hq)
  · rintro ⟨hcap,hcross⟩
    have one {i p q r : ℤ} (hi : i ∈ A) (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A)
        (he : (t-i)+p=q+r) : PairMatch (t-i) p q r :=
      hsafe i hi (Set.mem_insert_iff.mpr (Or.inl rfl))
        (Set.mem_insert_iff.mpr (Or.inr hp)) (Set.mem_insert_iff.mpr (Or.inr hq))
        (Set.mem_insert_iff.mpr (Or.inr hr)) he
    have three {p i j k : ℤ} (hp : p ∈ A) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
        (he : p+(t-i)=(t-j)+(t-k)) : PairMatch p (t-i) (t-j) (t-k) := by
      have hm := (one hp hi hj hk (by omega)).mirror t
      rcases hm with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩
    have mixed {i p j q : ℤ} (hi : i ∈ I) (hp : p ∈ J) (hj : j ∈ I) (hq : q ∈ J)
        (he : (t-i)+p=(t-j)+q) : PairMatch (t-i) p (t-j) q := by
      have h := hA (hJ hp) (hI hj) (hJ hq) (hI hi) (by omega)
      rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
      · exact Or.inl ⟨by omega,h₁⟩
      · have hiJ : i ∈ J := h₁ ▸ hp
        have hjJ : j ∈ J := h₂.symm ▸ hq
        have hij := hcap i hi hiJ j hj hjJ
        exact Or.inl ⟨by omega,by omega⟩
    intro a b c d ha hb hc hd he
    rcases ha with ha | ⟨ai,ha,rfl⟩ <;>
      rcases hb with hb | ⟨bi,hb,rfl⟩ <;>
      rcases hc with hc | ⟨ci,hc,rfl⟩ <;>
      rcases hd with hd | ⟨di,hd,rfl⟩
    · exact hA (hJ ha) (hJ hb) (hJ hc) (hJ hd) he
    · exact ((one (hI hd) (hJ hc) (hJ ha) (hJ hb) (by dsimp only at he ⊢; omega)).symm').swapRight
    · exact (one (hI hc) (hJ hd) (hJ ha) (hJ hb) (by dsimp only at he ⊢; omega)).symm'
    · exact False.elim (hcross ci hc di hd a ha b hb he.symm)
    · exact (one (hI hb) (hJ ha) (hJ hc) (hJ hd) (by dsimp only at he ⊢; omega)).swapLeft
    · exact ((mixed hb ha hd hc (by dsimp only at he ⊢; omega)).swapLeft).swapRight
    · exact (mixed hb ha hc hd (by dsimp only at he ⊢; omega)).swapLeft
    · exact three (hJ ha) (hI hb) (hI hc) (hI hd) he
    · exact one (hI ha) (hJ hb) (hJ hc) (hJ hd) he
    · exact (mixed ha hb hd hc (by dsimp only at he ⊢; omega)).swapRight
    · exact mixed ha hb hc hd he
    · exact (three (hJ hb) (hI ha) (hI hc) (hI hd) (by dsimp only at he ⊢; omega)).swapLeft
    · exact False.elim (hcross ai ha bi hb c hc d hd he)
    · exact (three (hJ hc) (hI hd) (hI ha) (hI hb) (by dsimp only at he ⊢; omega)).symm'
    · exact ((three (hJ hd) (hI hc) (hI ha) (hI hb) (by dsimp only at he ⊢; omega)).symm').swapRight
    · exact (hA (hI ha) (hI hb) (hI hc) (hI hd) (by dsimp only at he ⊢; omega)).mirror t

/-- The two necessary collision constraints in a quartet, recorded as
a finite exact model. No geometric or analytic premise enters this count. -/
def Feasible (I J : Finset (Fin 4)) : Prop :=
  (I ∩ J).card ≤ 1 ∧
    ∀ K : Finset (Fin 4), K.card = 2 → K ⊆ I → ¬ (Finset.univ \ K ⊆ J)

def cap (k : ℕ) : ℕ := if k ≤ 1 then 4 else if k = 2 then 2 else 1

instance (I J : Finset (Fin 4)) : Decidable (Feasible I J) := by
  unfold Feasible
  infer_instance

set_option maxRecDepth 10000 in
/-- Exact optimal retained size in the four-index model (all 16 index subsets). -/
theorem quartet_exact_budget :
    ∀ I : Finset (Fin 4), (∀ J, Feasible I J → J.card ≤ cap I.card) ∧
      ∃ J, Feasible I J ∧ J.card = cap I.card := by decide

end ReflectedRepair

#print axioms ReflectedRepair.repair_iff
#print axioms ReflectedRepair.quartet_exact_budget
