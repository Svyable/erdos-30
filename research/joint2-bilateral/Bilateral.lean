import Mathlib

namespace BilateralCapacity

def Sidon (A : Set ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

/-- Both endpoint families consume the same difference window. -/
theorem bilateral {L M R : ℕ} (l : Fin L → ℤ) (m : Fin M → ℤ)
    (r : Fin R → ℤ) (A : Set ℤ) (hA : Sidon A)
    (hl : ∀ i, l i ∈ A) (hm : ∀ i, m i ∈ A) (hr : ∀ i, r i ∈ A)
    (il : Function.Injective l) (im : Function.Injective m)
    (ir : Function.Injective r)
    (hLM : ∀ i j, l i < m j) (hMR : ∀ i j, m i < r j)
    (W : ℕ)
    (hleft : ∀ i j, m j - l i ≤ (W : ℤ))
    (hright : ∀ i j, r j - m i ≤ (W : ℤ)) :
    L * M + M * R ≤ W := by
  let f : (Fin L × Fin M) ⊕ (Fin M × Fin R) → ℤ :=
    Sum.elim (fun p => m p.2 - l p.1) (fun p => r p.2 - m p.1)
  have hf : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        change m x.2 - l x.1 = m y.2 - l y.1 at h
        rcases hA _ (hm x.2) _ (hl y.1) _ (hm y.2) _ (hl x.1) (by omega) with h₁ | h₂
        · have e₁ := il h₁.2.symm
          have e₂ := im h₁.1
          exact congrArg Sum.inl (Prod.ext e₁ e₂)
        · have := hLM x.1 x.2
          omega
      | inr y =>
        change m x.2 - l x.1 = r y.2 - m y.1 at h
        rcases hA _ (hm x.2) _ (hm y.1) _ (hr y.2) _ (hl x.1) (by omega) with h₁ | h₂
        · have := hMR x.2 y.2
          omega
        · have := hLM x.1 x.2
          omega
    | inr x =>
      cases y with
      | inl y =>
        change r x.2 - m x.1 = m y.2 - l y.1 at h
        rcases hA _ (hm y.2) _ (hm x.1) _ (hr x.2) _ (hl y.1) (by omega) with h₁ | h₂
        · have := hMR y.2 x.2
          omega
        · have := hLM y.1 y.2
          omega
      | inr y =>
        change r x.2 - m x.1 = r y.2 - m y.1 at h
        rcases hA _ (hr x.2) _ (hm y.1) _ (hr y.2) _ (hm x.1) (by omega) with h₁ | h₂
        · exact congrArg Sum.inr (Prod.ext (im h₁.2.symm) (ir h₁.1))
        · have := hMR x.1 x.2
          omega
  have hb : ∀ x, 0 < f x ∧ f x ≤ (W : ℤ) := by
    intro x
    cases x with
    | inl p =>
      change 0 < m p.2 - l p.1 ∧ m p.2 - l p.1 ≤ (W : ℤ)
      exact ⟨by have := hLM p.1 p.2; omega, hleft p.1 p.2⟩
    | inr p =>
      change 0 < r p.2 - m p.1 ∧ r p.2 - m p.1 ≤ (W : ℤ)
      exact ⟨by have := hMR p.1 p.2; omega, hright p.1 p.2⟩
  let g : (Fin L × Fin M) ⊕ (Fin M × Fin R) → Fin W :=
    fun x => ⟨(f x - 1).toNat, by have := hb x; omega⟩
  have hg : Function.Injective g := by
    intro x y h
    apply hf
    have he := congrArg Fin.val h
    change (f x - 1).toNat = (f y - 1).toNat at he
    have hx := hb x
    have hy := hb y
    omega
  simpa using Fintype.card_le_of_injective g hg

end BilateralCapacity
#print axioms BilateralCapacity.bilateral
