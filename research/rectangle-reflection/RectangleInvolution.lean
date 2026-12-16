import Lean

set_option autoImplicit false
set_option warningAsError true

namespace SidonRectangleInvolution

def signedOwner (A : Int → Prop) (u : Int → Int) : Prop :=
  ∀ d x, d≠0 → A x → A (x+d) → u d=x

def paired (A : Int → Prop) (u : Int → Int) (t h : Int) : Prop :=
  h≠0 ∧ h+t≠0 ∧ A (u h) ∧ A (u h+h) ∧ A (u (h+t)) ∧ A (u (h+t)+h+t)

def exchange (u : Int → Int) (t h : Int) : Int :=
  u h-u (h+t)-t

/-- Missing t forces both transverse edges to be nonzero. Uniqueness of
signed owners turns exchanging the longitudinal and transverse pairs
into an involution. -/
theorem swap_paired {A : Int → Prop} {u : Int → Int} {t h : Int}
    (hu : signedOwner A u) (ht : ∀ x, A x → ¬ A (x+t))
    (hh : paired A u t h) :
    paired A u t (exchange u t h) ∧ exchange u t (exchange u t h)=h := by
  obtain ⟨_,_,ha,hva,hb,hvb⟩ := hh
  let k := exchange u t h
  have he : k = u h-u (h+t)-t := rfl
  have hk : k≠0 := by
    intro hz
    apply ht _ hb
    have heq : u (h+t)+t=u h := by omega
    rwa [heq]
  have hkt : k+t≠0 := by
    intro hz
    apply ht _ hva
    have heq : u h+h+t=u (h+t)+h+t := by omega
    rwa [heq]
  have hu₁ : u k = u (h+t)+h+t := by
    apply hu _ _ hk hvb
    have heq : u (h+t)+h+t+k = u h+h := by omega
    rwa [heq]
  have hu₂ : u (k+t) = u (h+t) := by
    apply hu _ _ hkt hb
    have heq : u (h+t)+(k+t)=u h := by omega
    rwa [heq]
  change paired A u t k ∧ exchange u t k=h
  refine ⟨⟨hk,hkt,?_,?_,?_,?_⟩,?_⟩
  · rwa [hu₁]
  · rw [hu₁,show u (h+t)+h+t+k=u h+h by omega]
    exact hva
  · rwa [hu₂]
  · rw [hu₂,show u (h+t)+k+t=u h by omega]
    exact ha
  · unfold exchange
    rw [hu₁,hu₂]
    omega

/-- Each departure from any selected lag region has a unique entrance
back, and conversely. No bound on the displacement is inferred. -/
theorem exchange_escape_iff {A : Int → Prop} {u : Int → Int} {t h : Int} (inside : Int → Prop)
    (hu : signedOwner A u) (ht : ∀ x, A x → ¬ A (x+t)) (hh : paired A u t h) :
    (inside h ∧ ¬ inside (exchange u t h)) ↔
      (¬ inside (exchange u t h) ∧ inside (exchange u t (exchange u t h))) := by
  rw [(swap_paired hu ht hh).2]
  exact and_comm

end SidonRectangleInvolution

#print axioms SidonRectangleInvolution.swap_paired
#print axioms SidonRectangleInvolution.exchange_escape_iff
