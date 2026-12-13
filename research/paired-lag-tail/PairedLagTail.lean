import Lean
namespace SidonPairedLag

def Strong (A : Int → Prop) : Prop :=
  ∀ ⦃a b c d : Int⦄, A a → A b → A c → A d → a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def Owner (A : Int → Prop) (h u : Int) : Prop := A u ∧ A (u+h)

def Child (A : Int → Prop) (x a c d : Int) : Prop :=
  A a ∧ A c ∧ A d ∧ x+a=c+d

theorem owner_unique {A : Int → Prop} (hs : Strong A) {h u v : Int} (hh : h ≠ 0)
    (hu : Owner A h u) (hv : Owner A h v) : u = v := by
  rcases hs hu.2 hv.1 hv.2 hu.1 (by omega) with h|h <;> omega

/-- Positive child incidence is exactly a pair of actual shifted lag owners.
The lower owner of h+t is b; the lower owner of h is the other child. -/
theorem paired_child_iff {A : Int → Prop} {b t h a d : Int}
    (hb : A b) :
    Child A (b+t) a (b+t+h) d ↔ Owner A (h+t) b ∧ Owner A h d ∧ a=d+h := by
  constructor
  · rintro ⟨ha,hc,hd,he⟩
    have hae : a=d+h := by omega
    refine ⟨⟨hb,?_⟩,⟨hd,?_⟩,hae⟩
    · simpa [Int.add_assoc, Int.add_comm t h] using hc
    · simpa [← hae] using ha
  · rintro ⟨⟨_,hc⟩,⟨hd,ha⟩,rfl⟩
    refine ⟨ha,?_,hd,by omega⟩
    simpa [Int.add_assoc, Int.add_comm t h] using hc

def tail (x L c : Int) : Int := max 0 (c-x-L)
def cancel (x L c d : Int) : Int := min (max 0 (x-d)) (tail x L c)

/-- Exact remaining positive child weight after mixed-side cancellation.
Only pairs with both upper endpoints above x+L contribute. -/
theorem child_after_cancel {x L h d : Int} :
    tail x L (x+h) - cancel x L (x+h) d =
      min (max 0 (h-L)) (tail x L (d+h)) := by
  unfold cancel tail
  omega

theorem remainder_pos_iff {x L h d : Int} :
    0 < tail x L (x+h) - cancel x L (x+h) d ↔
      L < h ∧ x+L < d+h := by
  rw [child_after_cancel]
  unfold tail
  omega

theorem paired_child_unique {A : Int → Prop} (hs : Strong A) {b t h a d a' d' : Int}
    (hb : A b) (hh : 0 < h) (r : Child A (b+t) a (b+t+h) d)
    (r' : Child A (b+t) a' (b+t+h) d') : a=a' ∧ d=d' := by
  have ⟨_,h₁,e₁⟩ := (paired_child_iff hb).mp r
  have ⟨_,h₂,e₂⟩ := (paired_child_iff hb).mp r'
  have he := owner_unique hs (by omega : h ≠ 0) h₁ h₂
  omega
/-- If the lower location of h+t is b, the only inputs to retained tail weight
are the two upper endpoints and the anchored cutoff b+t+L. -/
theorem anchored_upper_endpoints {A : Int → Prop} {b t h a d : Int}
    (hb : A b) (r : Child A (b+t) a (b+t+h) d) (L : Int) :
    tail (b+t) L (b+t+h) - cancel (b+t) L (b+t+h) d =
      max 0 (min (b+t+h) a - (b+t+L)) := by
  have ⟨_,_,ha⟩ := (paired_child_iff hb).mp r
  rw [child_after_cancel, ← ha]
  unfold tail
  omega

def rowWeight (x L c d : Int) : Int :=
  tail x L c + if c=d then 0 else tail x L d

def rowCancellation (x L c d : Int) : Int :=
  cancel x L c d + if c=d then 0 else cancel x L d c

def rowDissipation (x L a c d : Int) : Int :=
  tail x L a + rowCancellation x L c d - rowWeight x L c d

/-- Convexity leaves exactly a nonnegative loss if L >= 0. Diagonal
children, precisely as in the geometry, are counted once. -/
theorem row_dissipation_nonneg {x L a c d : Int} (hL : 0 ≤ L)
    (row : x+a=c+d) : 0 ≤ rowDissipation x L a c d := by
  unfold rowDissipation rowWeight rowCancellation cancel tail
  omega

theorem row_dissipation_twice_high {x L a c d : Int} (hL : 0 ≤ L)
    (hc : x+L ≤ c) (hd : x+L ≤ d) (hne : c ≠ d) (row : x+a=c+d) :
    rowDissipation x L a c d = L := by
  unfold rowDissipation rowWeight rowCancellation cancel tail
  omega

/-- At a fixed missing lag t, a retained positive row has *two different*
upper endpoints and two different lower endpoints. -/
theorem paired_endpoints_distinct {A : Int → Prop} {b t h u : Int}
    (miss : ∀ z, ¬ Owner A t z) (h₁ : Owner A (h+t) b)
    (h₂ : Owner A h u) : b ≠ u ∧ b+t+h ≠ u+h := by
  constructor
  · intro he
    exact miss (u+h) ⟨h₂.2, by
      have e : u+h+t = b+(h+t) := by omega
      rw [e]
      exact h₁.2⟩
  · intro he
    exact miss b ⟨h₁.1, by
      have e : b+t = u := by omega
      rw [e]
      exact h₂.1⟩

/-- The directed ordered pair of upper endpoints is an injective code
for pairs of positive-lag owners at a fixed missing shift. -/
theorem upper_pair_injective {A : Int → Prop} (hs : Strong A)
    {t b h u b' h' u' : Int}
    (miss : ∀ z, ¬ Owner A t z)
    (r₁ : Owner A (h+t) b) (r₂ : Owner A h u)
    (r₁' : Owner A (h'+t) b') (r₂' : Owner A h' u')
    (same₁ : b+t+h = b'+t+h') (same₂ : u+h = u'+h') :
    b=b' ∧ h=h' ∧ u=u' := by
  have ne := (paired_endpoints_distinct miss r₁ r₂).1
  rcases hs r₁.1 r₂'.1 r₁'.1 r₂.1 (by omega) with e|e <;> omega

end SidonPairedLag
#print axioms SidonPairedLag.paired_endpoints_distinct
#print axioms SidonPairedLag.upper_pair_injective
#print axioms SidonPairedLag.anchored_upper_endpoints
#print axioms SidonPairedLag.row_dissipation_nonneg
#print axioms SidonPairedLag.row_dissipation_twice_high
#print axioms SidonPairedLag.owner_unique
#print axioms SidonPairedLag.paired_child_iff
#print axioms SidonPairedLag.child_after_cancel
#print axioms SidonPairedLag.remainder_pos_iff
#print axioms SidonPairedLag.paired_child_unique
