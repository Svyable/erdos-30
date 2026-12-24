import Mathlib

/-!
# Signed two-occurrence rigidity for positive Sidon lags
The finite algebraic spine does not assume a particular array size or search.
The set predicate is arbitrary, with ordinary unordered pair-sum uniqueness.
-/

namespace SidonLagSplit

def Sidon (A : ℤ → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d → a + b = c + d →
    (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def Signed (x p : ℤ) : Prop := x = p ∨ x = -p

def At (A : ℤ → Prop) (y p a : ℤ) : Prop := A a ∧ Signed (a-y) p

def Same (y z a b : ℤ) : Prop := a-y = b-z

def Opp (y z a b : ℤ) : Prop := a+b = y+z

theorem at_distinct {A : ℤ → Prop} {y p q a b : ℤ}
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : At A y p a) (hb : At A y q b) : a ≠ b := by
  rcases ha.2 with ha | ha <;> rcases hb.2 with hb | hb <;> omega

theorem signed_split {A : ℤ → Prop} {y z p a b : ℤ}
    (ha : At A y p a) (hb : At A z p b) : Same y z a b ∨ Opp y z a b := by
  unfold Same Opp
  rcases ha.2 with ha | ha <;> rcases hb.2 with hb | hb <;> omega

theorem same_unique {A : ℤ → Prop} {y z p q a b c d : ℤ}
    (hS : Sidon A) (hyz : y ≠ z) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : At A y p a) (hb : At A z p b)
    (hc : At A y q c) (hd : At A z q d)
    (h1 : Same y z a b) (h2 : Same y z c d) : False := by
  have hac := at_distinct hp hq hpq ha hc
  unfold Same at h1 h2
  rcases hS a d c b ha.1 hd.1 hc.1 hb.1 (by omega) with h | h <;> omega

theorem opposite_swap {A : ℤ → Prop} {y z p q a b c d : ℤ}
    (hS : Sidon A) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    (ha : At A y p a) (hb : At A z p b)
    (hc : At A y q c) (hd : At A z q d)
    (h1 : Opp y z a b) (h2 : Opp y z c d) : a = d ∧ b = c := by
  have hac := at_distinct hp hq hpq ha hc
  unfold Opp at h1 h2
  rcases hS a b c d ha.1 hb.1 hc.1 hd.1 (by omega) with h | h
  · exact False.elim (hac h.1)
  · exact h

theorem three_opposite_impossible {A : ℤ → Prop} {y z p q r a b c d e f : ℤ}
    (hS : Sidon A) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : At A y p a) (hb : At A z p b)
    (hc : At A y q c) (hd : At A z q d)
    (he : At A y r e) (hf : At A z r f)
    (h1 : Opp y z a b) (h2 : Opp y z c d) (h3 : Opp y z e f) : False := by
  have h12 := opposite_swap hS hp hq hpq ha hb hc hd h1 h2
  have h13 := opposite_swap hS hp hr hpr ha hb he hf h1 h3
  exact at_distinct hq hr hqr hc he (h12.2.symm.trans h13.2)

structure MirrorWitness (A : ℤ → Prop) (y z p q r : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  t : ℤ
  ma : A a
  mb : A b
  mc : A c
  md : A d
  ab : a ≠ b
  ac : a ≠ c
  ad : a ≠ d
  bc : b ≠ c
  bd : b ≠ d
  cd : c ≠ d
  halfSum : 2*t = a+b+c+d
  yMirror : y = t-d
  zMirror : z = t-c
  yp : Signed (a-y) p ∨ Signed (b-y) p ∨ Signed (c-y) p
  yq : Signed (a-y) q ∨ Signed (b-y) q ∨ Signed (c-y) q
  yr : Signed (a-y) r ∨ Signed (b-y) r ∨ Signed (c-y) r

theorem make_mirror {A : ℤ → Prop} {y z p q r a b c d e f : ℤ}
    (hS : Sidon A) (hyz : y ≠ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : At A y p a) (hb : At A z p b)
    (hc : At A y q c) (hd : At A z q d)
    (he : At A y r e) (hf : At A z r f)
    (h1 : Opp y z a b) (h2 : Opp y z c d) (h3 : Same y z e f) :
    Nonempty (MirrorWitness A y z p q r) := by
  have hs := opposite_swap hS hp hq hpq ha hb hc hd h1 h2
  unfold Same at h3
  unfold Opp at h1
  refine ⟨{
    a := a, b := c, c := e, d := f, t := y+f
    ma := ha.1, mb := hc.1, mc := he.1, md := hf.1
    ab := at_distinct hp hq hpq ha hc
    ac := at_distinct hp hr hpr ha he
    ad := ?_
    bc := at_distinct hq hr hqr hc he
    bd := ?_
    cd := by omega
    halfSum := by omega
    yMirror := by omega
    zMirror := by omega
    yp := Or.inl ha.2
    yq := Or.inr (Or.inl hc.2)
    yr := Or.inr (Or.inr he.2) }⟩
  · have hh := at_distinct hq hr hqr hd hf
    omega
  · have hh := at_distinct hp hr hpr hb hf
    omega

theorem swap_pq {A : ℤ → Prop} {y z p q r : ℤ} :
    Nonempty (MirrorWitness A y z p q r) → Nonempty (MirrorWitness A y z q p r) := by
  rintro ⟨h⟩
  exact ⟨⟨h.a, h.b, h.c, h.d, h.t, h.ma, h.mb, h.mc, h.md, h.ab, h.ac, h.ad, h.bc, h.bd, h.cd, h.halfSum, h.yMirror, h.zMirror, h.yq, h.yp, h.yr⟩⟩

theorem swap_qr {A : ℤ → Prop} {y z p q r : ℤ} :
    Nonempty (MirrorWitness A y z p q r) → Nonempty (MirrorWitness A y z p r q) := by
  rintro ⟨h⟩
  exact ⟨⟨h.a, h.b, h.c, h.d, h.t, h.ma, h.mb, h.mc, h.md, h.ab, h.ac, h.ad, h.bc, h.bd, h.cd, h.halfSum, h.yMirror, h.zMirror, h.yp, h.yr, h.yq⟩⟩

theorem three_lag_mirror {A : ℤ → Prop} {y z p q r a b c d e f : ℤ}
    (hS : Sidon A) (hyz : y ≠ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : At A y p a) (hb : At A z p b)
    (hc : At A y q c) (hd : At A z q d)
    (he : At A y r e) (hf : At A z r f) :
    Nonempty (MirrorWitness A y z p q r) := by
  rcases signed_split ha hb with h1 | h1 <;>
    rcases signed_split hc hd with h2 | h2 <;>
    rcases signed_split he hf with h3 | h3
  · exact False.elim (same_unique hS hyz hp hq hpq ha hb hc hd h1 h2)
  · exact False.elim (same_unique hS hyz hp hq hpq ha hb hc hd h1 h2)
  · exact False.elim (same_unique hS hyz hp hr hpr ha hb he hf h1 h3)
  · exact swap_pq (swap_qr (make_mirror hS hyz hq hr hp hqr hpq.symm hpr.symm
        hc hd he hf ha hb h2 h3 h1))
  · exact False.elim (same_unique hS hyz hq hr hqr hc hd he hf h2 h3)
  · exact swap_qr (make_mirror hS hyz hp hr hq hpr hpq hqr.symm
        ha hb he hf hc hd h1 h3 h2)
  · exact make_mirror hS hyz hp hq hr hpq hpr hqr ha hb hc hd he hf h1 h2 h3
  · exact False.elim (three_opposite_impossible hS hp hq hr hpq hpr hqr
        ha hb hc hd he hf h1 h2 h3)

-- Pair recovery: two distinct signed magnitudes recover the two disjoint
-- mark pairs, without choosing a sign convention for a hole.
theorem recover_difference_pair {A : ℤ → Prop} {a b c d : ℤ}
    (hS : Sidon A) (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hab : a ≠ b) (h : Signed (a-b) (c-d)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rcases h with h | h
  · rcases hS a d c b ha hd hc hb (by omega) with h' | h'
    · left; omega
    · omega
  · rcases hS a c d b ha hc hd hb (by omega) with h' | h'
    · right; omega
    · omega

theorem pair_magnitudes {t a b c d p q : ℤ} (hs : 2*t = a+b+c+d)
    (ha : Signed (a-(t-d)) p) (hb : Signed (b-(t-d)) q) :
    (Signed (a-b) (p+q) ∧ Signed (c-d) (p-q)) ∨
    (Signed (a-b) (p-q) ∧ Signed (c-d) (p+q)) := by
  unfold Signed at *
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> omega

theorem signed_trans {x y z : ℤ} (h1 : Signed x y) (h2 : Signed z y) :
    Signed x z := by
  unfold Signed at *
  omega

def Marks (a b c d x : ℤ) : Prop := x = a ∨ x = b ∨ x = c ∨ x = d

theorem pair_determines_marks {A : ℤ → Prop}
    {a b c d t a' b' c' d' t' p q : ℤ}
    (hS : Sidon A)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (ha' : A a') (hb' : A b') (hc' : A c') (hd' : A d')
    (hab : a ≠ b) (hcd : c ≠ d)
    (ht : 2*t = a+b+c+d) (ht' : 2*t' = a'+b'+c'+d')
    (hs1 : Signed (a-(t-d)) p) (hs2 : Signed (b-(t-d)) q)
    (hs1' : Signed (a'-(t'-d')) p) (hs2' : Signed (b'-(t'-d')) q) :
    ∀ x, Marks a b c d x ↔ Marks a' b' c' d' x := by
  rcases pair_magnitudes ht hs1 hs2 with h | h <;>
    rcases pair_magnitudes ht' hs1' hs2' with h' | h'
  · have h1 := recover_difference_pair hS ha hb ha' hb' hab (signed_trans h.1 h'.1)
    have h2 := recover_difference_pair hS hc hd hc' hd' hcd (signed_trans h.2 h'.2)
    intro x
    unfold Marks
    omega
  · have h1 := recover_difference_pair hS ha hb hc' hd' hab (signed_trans h.1 h'.2)
    have h2 := recover_difference_pair hS hc hd ha' hb' hcd (signed_trans h.2 h'.1)
    intro x
    unfold Marks
    omega
  · have h1 := recover_difference_pair hS ha hb hc' hd' hab (signed_trans h.1 h'.2)
    have h2 := recover_difference_pair hS hc hd ha' hb' hcd (signed_trans h.2 h'.1)
    intro x
    unfold Marks
    omega
  · have h1 := recover_difference_pair hS ha hb ha' hb' hab (signed_trans h.1 h'.1)
    have h2 := recover_difference_pair hS hc hd hc' hd' hcd (signed_trans h.2 h'.2)
    intro x
    unfold Marks
    omega

#print axioms three_lag_mirror
#print axioms pair_determines_marks
#print axioms same_unique
#print axioms opposite_swap
#print axioms pair_magnitudes

end SidonLagSplit
