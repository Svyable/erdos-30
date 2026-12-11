import Lean

/-! Four-point collision transfer. A canonical collision consists of two
positive equal-gap pairs, ordered by their starting marks. The middle
transposition preserves all marks and exchanges crossing and separated
collisions. No asymptotic Sidon bound is asserted. -/
namespace SidonCollisionTransfer

structure Collision where
  a : Int
  b : Int
  c : Int
  e : Int

def Valid (A : Int → Prop) (q : Collision) : Prop :=
  A q.a ∧ A q.b ∧ A q.c ∧ A q.e ∧
  q.a < q.c ∧ q.a < q.b ∧ q.c < q.e ∧ q.b - q.a = q.e - q.c

def flip (q : Collision) : Collision :=
  ⟨q.a, q.c, q.b, q.e⟩

def gap (q : Collision) : Int := q.b - q.a

def Touches (E : Int → Prop) (q : Collision) : Prop :=
  E q.a ∨ E q.b ∨ E q.c ∨ E q.e

theorem flip_flip (q : Collision) : flip (flip q) = q := by
  cases q
  rfl

theorem flip_injective {q r : Collision} (h : flip q = flip r) : q = r := by
  have h' := congrArg flip h
  simpa only [flip_flip] using h'

theorem flip_preserves_ownership (E : Int → Prop) (q : Collision) :
    Touches E (flip q) ↔ Touches E q := by
  simp only [Touches, flip]
  constructor
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem flip_valid {A : Int → Prop} {q : Collision} (h : Valid A q) :
    Valid A (flip q) := by
  rcases h with ⟨ha, hb, hc, he, hac, hab, hce, hd⟩
  simp only [Valid, flip]
  exact ⟨ha, hc, hb, he, hab, hac, by omega, by omega⟩

/-- Crossing and strictly separated collisions are paired bijectively;
the equality case is the three-term arithmetic progression. -/
theorem flip_exchanges_crossing (q : Collision) :
    (q.c < q.b ↔ (flip q).b < (flip q).c) ∧
    (q.b < q.c ↔ (flip q).c < (flip q).b) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem flip_fixed_of_ap (q : Collision) (h : q.b = q.c) : flip q = q := by
  cases q with
  | mk a b c e =>
    change b = c at h
    subst c
    rfl

/-- Explicit injection target for all collisions above half an interval's
diameter: the same four marks give a strictly short collision. -/
theorem long_to_short {A : Int → Prop} {q : Collision} {lo hi : Int}
    (h : Valid A q) (hl : lo ≤ q.a) (hr : q.e ≤ hi)
    (hLong : hi - lo < 2 * gap q) :
    Valid A (flip q) ∧ q.c < q.b ∧
      2 * gap (flip q) < hi - lo ∧ gap (flip q) < gap q := by
  have hv := flip_valid h
  rcases h with ⟨_, _, _, _, hac, hab, hce, hd⟩
  simp only [gap, flip] at hLong ⊢
  exact ⟨hv, by omega, by omega, by omega⟩

/-- The two collision gaps sum to the common span, exactly. -/
theorem gap_sum_span {A : Int → Prop} {q : Collision} (h : Valid A q) :
    gap q + gap (flip q) = q.e - q.a := by
  rcases h with ⟨_, _, _, _, _, _, _, hd⟩
  simp only [gap, flip]
  omega

/-- Microscopic version: near-diameter collisions inject into collisions
of gap at most H. No claim that intermediate scales are controlled. -/
theorem tail_to_head {A : Int → Prop} {q : Collision} {lo hi H : Int}
    (h : Valid A q) (hl : lo ≤ q.a) (hr : q.e ≤ hi)
    (ht : hi - lo - H ≤ gap q) :
    Valid A (flip q) ∧ gap (flip q) ≤ H := by
  have hs := gap_sum_span h
  exact ⟨flip_valid h, by omega⟩

def UniqueDifferences (A : Int → Prop) : Prop :=
  ∀ a b c e : Int, A a → A b → A c → A e →
    a < b → c < e → b - a = e - c → a = c ∧ b = e

def HalfUnique (A : Int → Prop) (lo hi : Int) : Prop :=
  ∀ a b c e : Int, A a → A b → A c → A e →
    a < b → c < e → b - a = e - c →
    2 * (b - a) ≤ hi - lo → a = c ∧ b = e

private theorem no_collision_of_half {A : Int → Prop} {lo hi : Int}
    (bound : ∀ x, A x → lo ≤ x ∧ x ≤ hi) (hs : HalfUnique A lo hi)
    (q : Collision) (h : Valid A q) : False := by
  rcases h with ⟨ha, hb, hc, he, hac, hab, hce, hd⟩
  by_cases short : 2 * (q.b - q.a) ≤ hi - lo
  · have heq := (hs q.a q.b q.c q.e ha hb hc he hab hce hd short).1
    omega
  · have hlo := (bound q.a ha).1
    have hhi := (bound q.e he).2
    have hshort : 2 * (q.c - q.a) ≤ hi - lo := by omega
    have hbe : q.b < q.e := by omega
    have heq : q.c - q.a = q.e - q.b := by omega
    have hbad := (hs q.a q.c q.b q.e ha hc hb he hac hbe heq hshort).1
    omega

theorem half_window_iff {A : Int → Prop} {lo hi : Int}
    (bound : ∀ x, A x → lo ≤ x ∧ x ≤ hi) :
    HalfUnique A lo hi ↔ UniqueDifferences A := by
  constructor
  · intro hs a b c e ha hb hc he hab hce hd
    by_cases h : a = c
    · exact ⟨h, by omega⟩
    · by_cases hac : a < c
      · exact False.elim (no_collision_of_half bound hs ⟨a,b,c,e⟩
          ⟨ha,hb,hc,he,hac,hab,hce,hd⟩)
      · have hca : c < a := by omega
        have hrev : e - c = b - a := hd.symm
        exact False.elim (no_collision_of_half bound hs ⟨c,e,a,b⟩
          ⟨hc,he,ha,hb,hca,hce,hab,hrev⟩)
  · intro h a b c e ha hb hc he hab hce hd _
    exact h a b c e ha hb hc he hab hce hd

/-- A repeated gap near the diameter is exactly a pair of equal internal
endpoint gaps with a shared deficit budget. The inverse is constructive. -/
theorem tail_collision_iff_endpoint_rectangle
    (A : Int → Prop) (lo hi H : Int)
    (bound : ∀ x, A x → lo ≤ x ∧ x ≤ hi)
    (hH : 2 * H < hi - lo) :
    (∃ q : Collision, Valid A q ∧ hi - lo - H ≤ gap q) ↔
    (∃ a c b e : Int, A a ∧ A c ∧ A b ∧ A e ∧
      lo ≤ a ∧ a < c ∧ c ≤ lo + H ∧
      hi - H ≤ b ∧ b < e ∧ e ≤ hi ∧
      c - a = e - b ∧ (c - lo) + (hi - e) ≤ H) := by
  constructor
  · rintro ⟨q, h, ht⟩
    rcases h with ⟨ha, hb, hc, he, hac, hab, hce, hd⟩
    have hla := (bound q.a ha).1
    have hhe := (bound q.e he).2
    change hi - lo - H ≤ q.b - q.a at ht
    exact ⟨q.a, q.c, q.b, q.e, ha, hc, hb, he,
      hla, hac, by omega, by omega, by omega, hhe, by omega, by omega⟩
  · rintro ⟨a,c,b,e,ha,hc,hb,he,hla,hac,hcl,hhb,hbe,hhe,hd,hbudget⟩
    have hab : a < b := by omega
    have hce : c < e := by omega
    have heq : b - a = e - c := by omega
    have ht : hi - lo - H ≤ b - a := by omega
    exact ⟨⟨a,b,c,e⟩, ⟨ha,hb,hc,he,hac,hab,hce,heq⟩, ht⟩

/-- In a near-diameter collision every short-gap owner lies in an endpoint
strip; it is not merely a collision somewhere in the middle. -/
theorem tail_collision_requires_shared_endpoint_gap
    {A : Int → Prop} {lo hi H : Int}
    (bound : ∀ x, A x → lo ≤ x ∧ x ≤ hi)
    {q : Collision} (h : Valid A q) (ht : hi - lo - H ≤ gap q) :
    q.c ≤ lo + H ∧ hi - H ≤ q.b ∧
      0 < gap (flip q) ∧ gap (flip q) ≤ H := by
  have hs := tail_to_head h (bound q.a h.1).1 (bound q.e h.2.2.2.1).2 ht
  rcases h with ⟨ha,hb,hc,he,hac,hab,hce,hd⟩
  have hla := (bound q.a ha).1
  have hhe := (bound q.e he).2
  change hi - lo - H ≤ q.b - q.a at ht
  refine ⟨by omega, by omega, ?_, hs.2⟩
  change 0 < q.c - q.a
  omega

#print axioms tail_collision_iff_endpoint_rectangle
#print axioms tail_collision_requires_shared_endpoint_gap
#print axioms flip_injective
#print axioms flip_preserves_ownership
#print axioms flip_valid
#print axioms flip_exchanges_crossing
#print axioms flip_fixed_of_ap
#print axioms long_to_short
#print axioms gap_sum_span
#print axioms tail_to_head
#print axioms half_window_iff

end SidonCollisionTransfer
