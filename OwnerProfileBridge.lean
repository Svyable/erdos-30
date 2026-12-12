/-
  Actual-pair deficit ledger for the Erdős #30 owner profile.

  This file connects the original Nat Sidon interface to integer owners,
  derives the subtraction of sums already used by a disjoint pair family,
  and exposes (rather than assumes away) owners escaping a chosen sum band.
  A normalized profile or moment bound on that escape term remains open.
-/
import Erdos30
import OwnerTransversal

set_option autoImplicit false

namespace OwnerTransversal

/-- The integer copy of the original natural-number Sidon family. -/
def intLift (A : Finset ℕ) : Finset ℤ := A.image (fun a : ℕ => (a : ℤ))

/-- Exact bridge from the original FC-compatible sum predicate.
The interval is still a natural/integer interval; no real-set relaxation. -/
theorem nat_sidon_iff_intLift (A : Finset ℕ) :
    IsSidon (A : Set ℕ) ↔ IsSidonDiff (intLift A) := by
  constructor
  · intro hA
    apply (sidonDiff_iff_sum_unique (intLift A)).mpr
    intro a ha b hb c hc d hd he
    obtain ⟨a',ha',rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b',hb',rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d',hd',rfl⟩ := Finset.mem_image.mp hd
    have hn : a'+b'=c'+d' := by exact_mod_cast he
    rcases hA a' ha' c' hc' b' hb' d' hd' hn with hh | hh
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩
  · intro hA a ha c hc b hb d hd he
    have ha' : (a : ℤ) ∈ intLift A := Finset.mem_image.mpr ⟨a,ha,rfl⟩
    have hb' : (b : ℤ) ∈ intLift A := Finset.mem_image.mpr ⟨b,hb,rfl⟩
    have hc' : (c : ℤ) ∈ intLift A := Finset.mem_image.mpr ⟨c,hc,rfl⟩
    have hd' : (d : ℤ) ∈ intLift A := Finset.mem_image.mpr ⟨d,hd,rfl⟩
    have hs := (sidonDiff_iff_sum_unique (intLift A)).mp hA
      (a : ℤ) ha' (b : ℤ) hb' (c : ℤ) hc' (d : ℤ) hd'
      (by exact_mod_cast he)
    rcases hs with hh | hh
    · exact Or.inl ⟨by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

theorem intLift_card (A : Finset ℕ) : (intLift A).card = A.card := by
  exact Finset.card_image_of_injective (f := fun a : ℕ => (a : ℤ)) A
    (fun _ _ h => Int.ofNat.inj h)

/-- The bridge preserves the original interval at exactly the same N. -/
theorem intLift_interval {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Finset.Icc 1 N) :
    intLift A ⊆ Finset.Icc (1 : ℤ) (N : ℤ) := by
  intro a ha
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp ha
  have hb := Finset.mem_Icc.mp (hA hn)
  exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩

/-- Positive ordered pairs with a difference in W; these are actual owners. -/
def ownerPairs (A W : Finset ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter (fun p => p.1 < p.2 ∧ p.2-p.1 ∈ W)

theorem mem_ownerPairs {A W : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ ownerPairs A W ↔
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2-p.1 ∈ W := by
  simp only [ownerPairs,Finset.mem_filter,Finset.mem_product]
  constructor
  · rintro ⟨⟨hx,hy⟩,hlt,hw⟩
    exact ⟨hx,hy,hlt,hw⟩
  · rintro ⟨hx,hy,hlt,hw⟩
    exact ⟨⟨hx,hy⟩,hlt,hw⟩

theorem ownerPairs_image (A W : Finset ℤ) :
    (ownerPairs A W).image (fun p => p.2-p.1) = W ∩ posDiffs A := by
  ext d
  constructor
  · intro hd
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hx,hy,hlt,hw⟩ := mem_ownerPairs.mp hp
    exact Finset.mem_inter.mpr
      ⟨hw,mem_posDiffs.mpr ⟨p.1,hx,p.2,hy,hlt,rfl⟩⟩
  · intro hd
    obtain ⟨hw,hp⟩ := Finset.mem_inter.mp hd
    obtain ⟨x,hx,y,hy,hlt,he⟩ := mem_posDiffs.mp hp
    exact Finset.mem_image.mpr ⟨(x,y),
      mem_ownerPairs.mpr ⟨hx,hy,hlt,he.symm ▸ hw⟩,he⟩

/-- Counting actual owners is exactly counting present differences. -/
theorem ownerPairs_card {A : Finset ℤ} (hA : IsSidonDiff A) (W : Finset ℤ) :
    (ownerPairs A W).card = (W ∩ posDiffs A).card := by
  rw [← ownerPairs_image]
  symm
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hp₁,hp₂,hpl,-⟩ := mem_ownerPairs.mp hp
  obtain ⟨hq₁,hq₂,-,-⟩ := mem_ownerPairs.mp hq
  obtain ⟨h₁,h₂⟩ := owner_unique hA hp₁ hp₂ hq₁ hq₂ he (by omega)
  exact Prod.ext h₁ h₂

/-- Sums are injective on the positive ordered pairs of one Sidon set. -/
theorem positive_sum_injective {A : Finset ℤ} (hA : IsSidonDiff A)
    {p q : ℤ × ℤ}
    (hp : p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hq : q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2)
    (he : p.1+p.2=q.1+q.2) : p=q := by
  rcases (sidonDiff_iff_sum_unique A).mp hA
      p.1 hp.1 p.2 hp.2.1 q.1 hq.1 q.2 hq.2.1 he with hh | hh
  · exact Prod.ext hh.1 hh.2
  · exfalso
    omega

/-- Both resources are charged by the same pairs. Sums already used by
Q and the diagonal are unavailable to the retained owner family. -/
def residualCapacity (A D S : Finset ℤ) (Q : Finset (ℤ × ℤ)) : ℕ :=
  min (D.filter (fun d => d%2=0)).card
      (((S \ Q.image (fun q => q.1+q.2)) \ A.image (fun a => a+a)).filter
        (fun s => s%2=0)).card +
  min (D.filter (fun d => d%2=1)).card
      (((S \ Q.image (fun q => q.1+q.2)) \ A.image (fun a => a+a)).filter
        (fun s => s%2=1)).card

theorem joint_capacity_excluding {A : Finset ℤ} (hA : IsSidonDiff A)
    (P Q : Finset (ℤ × ℤ)) (D S : Finset ℤ)
    (hP : ∀ p ∈ P, p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)
    (hQ : ∀ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2)
    (hPQ : Disjoint P Q)
    (hD : ∀ p ∈ P, p.2-p.1 ∈ D)
    (hS : ∀ p ∈ P, p.1+p.2 ∈ S) :
    P.card ≤ residualCapacity A D S Q := by
  apply joint_parity_capacity hA P D (S \ Q.image (fun q => q.1+q.2)) hP hD
  intro p hp
  refine Finset.mem_sdiff.mpr ⟨hS p hp,?_⟩
  intro hs
  obtain ⟨q,hq,he⟩ := Finset.mem_image.mp hs
  have hpq : p=q := positive_sum_injective hA (hP p hp) (hQ q hq) he.symm
  exact (Finset.disjoint_left.mp hPQ) hp (hpq.symm ▸ hq)

/-- No containment in S is assumed: owners outside S are explicitly charged. -/
def escapingOwners (A W S : Finset ℤ) : Finset (ℤ × ℤ) :=
  (ownerPairs A W).filter (fun p => p.1+p.2 ∉ S)

/-- Unconditional finite deficit ledger. The three payments are missing
differences, simultaneous residual capacity, and escaping owner sums.
Q consists of actual positive pairs whose differences are outside W. -/
theorem owner_escape_tradeoff {A : Finset ℤ} (hA : IsSidonDiff A)
    (W S : Finset ℤ) (Q : Finset (ℤ × ℤ))
    (hQ : ∀ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2)
    (hQout : ∀ q ∈ Q, q.2-q.1 ∉ W) :
    W.card ≤ (W \ posDiffs A).card + residualCapacity A W S Q +
      (escapingOwners A W S).card := by
  let P := (ownerPairs A W).filter (fun p => p.1+p.2 ∈ S)
  have hp (p : ℤ × ℤ) (h : p ∈ P) :
      p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 ∧ p.2-p.1 ∈ W :=
    mem_ownerPairs.mp (Finset.mem_filter.mp h).1
  have hPQ : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro p hpP hpQ
    exact hQout p hpQ (hp p hpP).2.2.2
  have hcap := joint_capacity_excluding hA P Q W S
    (fun p hpP => ⟨(hp p hpP).1,(hp p hpP).2.1,(hp p hpP).2.2.1⟩)
    hQ hPQ (fun p hpP => (hp p hpP).2.2.2)
    (fun _ hpP => (Finset.mem_filter.mp hpP).2)
  have hpart : P.card + (escapingOwners A W S).card = (ownerPairs A W).card :=
    Finset.card_filter_add_card_filter_not _
  have howners := ownerPairs_card hA W
  have hmissing := Finset.card_sdiff_add_card_inter W (posDiffs A)
  omega

/-- A quantitative cut on one actual family: deficient residual capacity
forces either missing differences or escaping owner sums at the same scale. -/
theorem owner_gap_or_escape {A : Finset ℤ} (hA : IsSidonDiff A)
    (W S : Finset ℤ) (Q : Finset (ℤ × ℤ)) (t : ℕ)
    (hQ : ∀ q ∈ Q, q.1 ∈ A ∧ q.2 ∈ A ∧ q.1 < q.2)
    (hQout : ∀ q ∈ Q, q.2-q.1 ∉ W)
    (hgap : residualCapacity A W S Q + 2*t ≤ W.card) :
    t ≤ (W \ posDiffs A).card ∨ t ≤ (escapingOwners A W S).card := by
  have h := owner_escape_tradeoff hA W S Q hQ hQout
  omega

/-- Re-proves the wrap cardinality with the repaired, nonvacuous predicate. -/
theorem genuine_wrap_card {A L R : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A)
    (hlt : ∀ l ∈ L, ∀ r ∈ R, l < r) (N : ℤ) :
    (wrapSet L R N).card = L.card*R.card := by
  calc
    (wrapSet L R N).card = (L ×ˢ R).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq he
      obtain ⟨hpL,hpR⟩ := Finset.mem_product.mp hp
      obtain ⟨hqL,hqR⟩ := Finset.mem_product.mp hq
      change p.1+N-p.2=q.1+N-q.2 at he
      have hd : p.2-p.1=q.2-q.1 := by omega
      have hpos : 0 < p.2-p.1 := by have := hlt p.1 hpL p.2 hpR; omega
      obtain ⟨h₁,h₂⟩ := owner_unique hA (hL hpL) (hR hpR) (hL hqL) (hR hqR) hd hpos
      exact Prod.ext h₁ h₂
    _ = L.card*R.card := Finset.card_product L R

/-- Cross-cluster sums are unavailable to wrap owners by actual separation.
This supplies Q from the same endpoint clusters that define W. -/
theorem wrap_escape_tradeoff {A L R : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (N B : ℤ) (hB : 0 ≤ B)
    (hsep : ∀ l ∈ L, ∀ r ∈ R, B < r-l)
    (hW : ∀ w ∈ wrapSet L R N, w ≤ B) (S : Finset ℤ) :
    L.card*R.card ≤
      (wrapSet L R N \ posDiffs A).card +
      residualCapacity A (wrapSet L R N) S (L ×ˢ R) +
      (escapingOwners A (wrapSet L R N) S).card := by
  have hlt : ∀ l ∈ L, ∀ r ∈ R, l < r := by
    intro l hl r hr
    have := hsep l hl r hr
    omega
  rw [← genuine_wrap_card hA hL hR hlt N]
  apply owner_escape_tradeoff hA
  · intro p hp
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    exact ⟨hL hl,hR hr,hlt p.1 hl p.2 hr⟩
  · intro p hp hw
    obtain ⟨hl,hr⟩ := Finset.mem_product.mp hp
    have hs := hsep p.1 hl p.2 hr
    have hw' := hW (p.2-p.1) hw
    omega

/-- The full ledger applies to the original natural-number Sidon predicate. -/
theorem nat_owner_escape_tradeoff (A : Finset ℕ) (hA : IsSidon (A : Set ℕ))
    (W S : Finset ℤ) (Q : Finset (ℤ × ℤ))
    (hQ : ∀ q ∈ Q, q.1 ∈ intLift A ∧ q.2 ∈ intLift A ∧ q.1 < q.2)
    (hQout : ∀ q ∈ Q, q.2-q.1 ∉ W) :
    W.card ≤ (W \ posDiffs (intLift A)).card + residualCapacity (intLift A) W S Q +
      (escapingOwners (intLift A) W S).card :=
  owner_escape_tradeoff ((nat_sidon_iff_intLift A).mp hA) W S Q hQ hQout

/-- A removed actual pair sum forces a missing-difference payment. -/
theorem missing_payment_control :
    let A : Finset ℤ := {0,1,3}
    let W : Finset ℤ := {1,5}
    let S : Finset ℤ := {1,3}
    let Q : Finset (ℤ × ℤ) := {(0,3)}
    residualCapacity A W S Q = 1 ∧
      (W \ posDiffs A).card = 1 ∧ (escapingOwners A W S).card = 0 := by decide

/-- Falsifier of deleting the escape term: all differences are present,
but the chosen sum band misses an actual owner. -/
theorem escape_payment_control :
    let A : Finset ℤ := {0,1,3}
    let W : Finset ℤ := {1,3}
    let S : Finset ℤ := {1}
    let Q : Finset (ℤ × ℤ) := {(1,3)}
    residualCapacity A W S Q = 1 ∧
      (W \ posDiffs A).card = 0 ∧ (escapingOwners A W S).card = 1 := by decide

/-- Exact saturation on a genuine Sidon family remains possible. -/
theorem ledger_saturation_control :
    let A : Finset ℤ := {0,1,3}
    let W : Finset ℤ := {1,2,3}
    let S : Finset ℤ := {1,3,4}
    residualCapacity A W S ∅ = W.card ∧
      (W \ posDiffs A).card = 0 ∧ (escapingOwners A W S).card = 0 := by decide

#print axioms nat_sidon_iff_intLift
#print axioms intLift_card
#print axioms intLift_interval
#print axioms ownerPairs_card
#print axioms positive_sum_injective
#print axioms joint_capacity_excluding
#print axioms owner_escape_tradeoff
#print axioms owner_gap_or_escape
#print axioms genuine_wrap_card
#print axioms wrap_escape_tradeoff
#print axioms nat_owner_escape_tradeoff
#print axioms missing_payment_control
#print axioms escape_payment_control
#print axioms ledger_saturation_control

end OwnerTransversal
