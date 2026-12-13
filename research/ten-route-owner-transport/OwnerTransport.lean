import Mathlib

namespace SidonOwnerTransport

def SignedUnique (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a ≠ b → c ≠ d → b - a = d - c → a = c ∧ b = d

def SumUnique (A : Finset ℤ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

theorem signedUnique_of_sumUnique (A : Finset ℤ) (hA : SumUnique A) :
    SignedUnique A := by
  intro a ha b hb c hc d hd hab _hcd he
  rcases hA b hb c hc d hd a ha (by omega) with h | h
  · exact ⟨h.2.symm,h.1⟩
  · exact (hab h.1.symm).elim

def signedD (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).filter fun p => p.1 ≠ p.2).image fun p => p.2 - p.1

theorem mem_signedD {A : Finset ℤ} {a b : ℤ}
    (ha : a ∈ A) (hb : b ∈ A) (hne : a ≠ b) :
    b - a ∈ signedD A := by
  apply Finset.mem_image.mpr
  exact ⟨(a,b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,hne⟩, rfl⟩

/-- Localized two-sided ownership constraint: translates of the two
    populations must occupy disjoint subsets of a single lag intersection.
    B and C may overlap as sets of marks; their lag images cannot. -/
theorem localized_transport (A B C I : Finset ℤ) (b c : ℤ)
    (hA : SignedUnique A) (hb : b ∈ A) (hc : c ∈ A) (_hbc : b ≠ c)
    (hB : ∀ a ∈ B, a ∈ A ∧ a ≠ b ∧ a ≠ c ∧ b-a ∈ I)
    (hC : ∀ a ∈ C, a ∈ A ∧ a ≠ b ∧ a ≠ c ∧ a-c ∈ I) :
    B.card + C.card ≤
      (I.filter fun d => d ∈ signedD A ∧ d+(c-b) ∈ signedD A).card := by
  let L := B.image (fun a => b-a)
  let R := C.image (fun a => a-c)
  have hL : L.card = B.card :=
    Finset.card_image_of_injective _ (by intro x y h; change b-x = b-y at h; omega)
  have hR : R.card = C.card :=
    Finset.card_image_of_injective _ (by intro x y h; change x-c = y-c at h; omega)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_left]
    intro d hdL hdR
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hdL
    obtain ⟨z,hz,hf⟩ := Finset.mem_image.mp hdR
    obtain ⟨haA,hab,hac,_⟩ := hB a ha
    obtain ⟨hzA,hzb,hzc,_⟩ := hC z hz
    have e := hA a haA b hb c hc z hzA hab hzc.symm (by omega)
    exact hac e.1
  have hsub : L ∪ R ⊆ I.filter (fun d => d ∈ signedD A ∧ d+(c-b) ∈ signedD A) := by
    intro d hd
    rcases Finset.mem_union.mp hd with hl | hr
    · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hl
      obtain ⟨haA,hab,hac,hi⟩ := hB a ha
      subst d
      apply Finset.mem_filter.mpr
      refine ⟨hi,mem_signedD haA hb hab,?_⟩
      convert mem_signedD haA hc hac using 1 <;> omega
    · obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hr
      obtain ⟨haA,hab,hac,hi⟩ := hC a ha
      subst d
      apply Finset.mem_filter.mpr
      refine ⟨hi,mem_signedD hc haA hac.symm,?_⟩
      convert mem_signedD hb haA hab.symm using 1 <;> omega
  have hh := Finset.card_le_card hsub
  rwa [Finset.card_union_of_disjoint hdisj,hL,hR] at hh

/-- Short-window Fourier/Toeplitz positivity is automatic in the
    all-lags-occupied relaxation. No geometric inference from this alone. -/
theorem full_band_quadratic {ι : Type*} (s : Finset ι) (v : ι → ℝ)
    (k : ℝ) (hk : 1 ≤ k) :
    0 ≤ (k-1)*(∑ i ∈ s, (v i)^2)+(∑ i ∈ s, v i)^2 := by
  exact add_nonneg (mul_nonneg (by linarith)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _)

end SidonOwnerTransport
#print axioms SidonOwnerTransport.localized_transport
#print axioms SidonOwnerTransport.full_band_quadratic
#print axioms SidonOwnerTransport.signedUnique_of_sumUnique
