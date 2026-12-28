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


theorem signed_distinct {x p q : ℤ} (hp : 0 < p) (hq : 0 < q)
    (hpq : p ≠ q) (h1 : Signed x p) (h2 : Signed x q) : False := by
  unfold Signed at *
  omega

-- The center is recovered as well as the set of four marks.
theorem pair_determines_center {A : ℤ → Prop}
    {a b c d t a' b' c' d' t' p q : ℤ}
    (hS : Sidon A)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (ha' : A a') (hb' : A b') (hc' : A c') (hd' : A d')
    (hab : a ≠ b) (hcd : c ≠ d)
    (ht : 2*t = a+b+c+d) (ht' : 2*t' = a'+b'+c'+d')
    (hs1 : Signed (a-(t-d)) p) (hs2 : Signed (b-(t-d)) q)
    (hs1' : Signed (a'-(t'-d')) p) (hs2' : Signed (b'-(t'-d')) q) :
    t = t' := by
  rcases pair_magnitudes ht hs1 hs2 with h | h <;>
    rcases pair_magnitudes ht' hs1' hs2' with h' | h'
  · have h1 := recover_difference_pair hS ha hb ha' hb' hab (signed_trans h.1 h'.1)
    have h2 := recover_difference_pair hS hc hd hc' hd' hcd (signed_trans h.2 h'.2)
    omega
  · have h1 := recover_difference_pair hS ha hb hc' hd' hab (signed_trans h.1 h'.2)
    have h2 := recover_difference_pair hS hc hd ha' hb' hcd (signed_trans h.2 h'.1)
    omega
  · have h1 := recover_difference_pair hS ha hb hc' hd' hab (signed_trans h.1 h'.2)
    have h2 := recover_difference_pair hS hc hd ha' hb' hcd (signed_trans h.2 h'.1)
    omega
  · have h1 := recover_difference_pair hS ha hb ha' hb' hab (signed_trans h.1 h'.1)
    have h2 := recover_difference_pair hS hc hd hc' hd' hcd (signed_trans h.2 h'.2)
    omega

theorem witness_pair {A : ℤ → Prop} {y z p q r : ℤ}
    (h : MirrorWitness A y z p q r)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    ∃ a b c, A a ∧ A b ∧ A c ∧ a ≠ b ∧ c ≠ h.d ∧
      2*h.t = a+b+c+h.d ∧ Signed (a-y) p ∧ Signed (b-y) q ∧
      (∀ x, Marks a b c h.d x ↔ Marks h.a h.b h.c h.d x) := by
  rcases h.yp with h1 | h1 | h1 <;> rcases h.yq with h2 | h2 | h2
  · exact False.elim (signed_distinct hp hq hpq h1 h2)
  · exact ⟨h.a,h.b,h.c,h.ma,h.mb,h.mc,h.ab,h.cd,h.halfSum,h1,h2,fun _ => Iff.rfl⟩
  · refine ⟨h.a,h.c,h.b,h.ma,h.mc,h.mb,h.ac,h.bd,by have := h.halfSum; omega,h1,h2,?_⟩
    intro x; unfold Marks; omega
  · refine ⟨h.b,h.a,h.c,h.mb,h.ma,h.mc,h.ab.symm,h.cd,by have := h.halfSum; omega,h1,h2,?_⟩
    intro x; unfold Marks; omega
  · exact False.elim (signed_distinct hp hq hpq h1 h2)
  · refine ⟨h.b,h.c,h.a,h.mb,h.mc,h.ma,h.bc,h.ad,by have := h.halfSum; omega,h1,h2,?_⟩
    intro x; unfold Marks; omega
  · refine ⟨h.c,h.a,h.b,h.mc,h.ma,h.mb,h.ac.symm,h.bd,by have := h.halfSum; omega,h1,h2,?_⟩
    intro x; unfold Marks; omega
  · refine ⟨h.c,h.b,h.a,h.mc,h.mb,h.ma,h.bc.symm,h.ad,by have := h.halfSum; omega,h1,h2,?_⟩
    intro x; unfold Marks; omega
  · exact False.elim (signed_distinct hp hq hpq h1 h2)

theorem witnesses_same {A : ℤ → Prop} {y z w p q r : ℤ}
    (hS : Sidon A) (h : MirrorWitness A y z p q r)
    (h' : MirrorWitness A y w p q r)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    h.t = h'.t ∧ ∀ x, Marks h.a h.b h.c h.d x ↔ Marks h'.a h'.b h'.c h'.d x := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hcd,ht,hp1,hq1,heq⟩ := witness_pair h hp hq hpq
  obtain ⟨a',b',c',ha',hb',hc',hab',hcd',ht',hp1',hq1',heq'⟩ := witness_pair h' hp hq hpq
  have p1 : Signed (a-(h.t-h.d)) p := by rw [← h.yMirror]; exact hp1
  have q1 : Signed (b-(h.t-h.d)) q := by rw [← h.yMirror]; exact hq1
  have p1' : Signed (a'-(h'.t-h'.d)) p := by rw [← h'.yMirror]; exact hp1'
  have q1' : Signed (b'-(h'.t-h'.d)) q := by rw [← h'.yMirror]; exact hq1'
  have hcentre := pair_determines_center hS ha hb hc h.md ha' hb' hc' h'.md
    hab hcd ht ht' p1 q1 p1' q1'
  have hmarks := pair_determines_marks hS ha hb hc h.md ha' hb' hc' h'.md
    hab hcd ht ht' p1 q1 p1' q1'
  exact ⟨hcentre,fun x => (heq x).symm.trans ((hmarks x).trans (heq' x))⟩

def Realizes (A : ℤ → Prop) (y p q r : ℤ) : Prop :=
  ∃ a b c, At A y p a ∧ At A y q b ∧ At A y r c

theorem global_mirror_rigidity {A : ℤ → Prop} {y z p q r : ℤ}
    (hS : Sidon A) (hyz : y ≠ z) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hy : Realizes A y p q r) (hz : Realizes A z p q r) :
    ∃ h : MirrorWitness A y z p q r,
      ∀ w, Realizes A w p q r → Marks h.a h.b h.c h.d (h.t-w) := by
  obtain ⟨a,c,e,ha,hc,he⟩ := hy
  obtain ⟨b,d,f,hb,hd,hf⟩ := hz
  obtain ⟨h⟩ := three_lag_mirror hS hyz hp hq hr hpq hpr hqr ha hb hc hd he hf
  refine ⟨h,?_⟩
  intro w hw
  by_cases hwy : y = w
  · have hm := h.yMirror
    unfold Marks
    omega
  obtain ⟨b',d',f',hb',hd',hf'⟩ := hw
  obtain ⟨h'⟩ := three_lag_mirror hS hwy hp hq hr hpq hpr hqr ha hb' hc hd' he hf'
  have heq := witnesses_same hS h h' hp hq hpq
  have hmem : Marks h'.a h'.b h'.c h'.d (h'.t-w) := by
    have hm := h'.zMirror
    unfold Marks
    omega
  have hmem' := (heq.2 (h'.t-w)).mpr hmem
  rw [heq.1]
  exact hmem'

#print axioms global_mirror_rigidity
#print axioms pair_determines_center

-- A quartet's entire lag signature is independent of which mark is omitted.
def QuartetLags (a b c d t p : ℤ) : Prop :=
  Signed (a+b-t) p ∨ Signed (a+c-t) p ∨ Signed (a+d-t) p

theorem quartet_lags_at_mirror {a b c d t p : ℤ} (ht : 2*t = a+b+c+d) :
    QuartetLags a b c d t p ↔
    Signed (a-(t-d)) p ∨ Signed (b-(t-d)) p ∨ Signed (c-(t-d)) p := by
  unfold QuartetLags Signed
  omega

theorem quartet_lags_pair_sum {a b c d t p : ℤ} (ht : 2*t = a+b+c+d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
    QuartetLags a b c d t p ↔
      ∃ m n, Marks a b c d m ∧ Marks a b c d n ∧ m ≠ n ∧ Signed (m+n-t) p := by
  constructor
  · rintro (h | h | h)
    · exact ⟨a,b,Or.inl rfl,Or.inr (Or.inl rfl),hab,h⟩
    · exact ⟨a,c,Or.inl rfl,Or.inr (Or.inr (Or.inl rfl)),hac,h⟩
    · exact ⟨a,d,Or.inl rfl,Or.inr (Or.inr (Or.inr rfl)),had,h⟩
  · rintro ⟨m,n,hm,hn,hmn,h⟩
    unfold Marks at hm hn
    unfold QuartetLags Signed at *
    omega

theorem pair_determines_lag_signature {A : ℤ → Prop}
    {a b c d t a' b' c' d' t' p q : ℤ}
    (hS : Sidon A)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (ha' : A a') (hb' : A b') (hc' : A c') (hd' : A d')
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d)
    (hab' : a' ≠ b') (hac' : a' ≠ c') (had' : a' ≠ d')
    (ht : 2*t = a+b+c+d) (ht' : 2*t' = a'+b'+c'+d')
    (hs1 : Signed (a-(t-d)) p) (hs2 : Signed (b-(t-d)) q)
    (hs1' : Signed (a'-(t'-d')) p) (hs2' : Signed (b'-(t'-d')) q) :
    ∀ s, QuartetLags a b c d t s ↔ QuartetLags a' b' c' d' t' s := by
  have hmarks := pair_determines_marks hS ha hb hc hd ha' hb' hc' hd'
    hab hcd ht ht' hs1 hs2 hs1' hs2'
  have hcentre := pair_determines_center hS ha hb hc hd ha' hb' hc' hd'
    hab hcd ht ht' hs1 hs2 hs1' hs2'
  intro s
  rw [quartet_lags_pair_sum ht hab hac had, quartet_lags_pair_sum ht' hab' hac' had']
  constructor
  · rintro ⟨m,n,hm,hn,hmn,hs⟩
    exact ⟨m,n,(hmarks m).mp hm,(hmarks n).mp hn,hmn,by rw [← hcentre]; exact hs⟩
  · rintro ⟨m,n,hm,hn,hmn,hs⟩
    exact ⟨m,n,(hmarks m).mpr hm,(hmarks n).mpr hn,hmn,by rw [hcentre]; exact hs⟩

#print axioms pair_determines_lag_signature
#print axioms quartet_lags_at_mirror

def LagTripleAt (y : ℤ) (Q : Finset ℤ) : Finset ℕ :=
  Q.image fun m => (m-y).natAbs

-- Positive lag occurrences; the statement is stronger than the version
-- restricted to globally unspent lags.
def RealizesFin (A : Finset ℤ) (T : Finset ℕ) (y : ℤ) : Prop :=
  T.card = 3 ∧ ∀ p ∈ T, 0 < p ∧ ∃ m ∈ A, (m-y).natAbs = p

theorem realizes_fin_triple {A : Finset ℤ} {T : Finset ℕ}
    {y : ℤ} {p q r : ℕ} (hT : T = {p,q,r}) (hy : RealizesFin A T y) :
    Realizes (fun m => m ∈ A) y p q r := by
  obtain ⟨_,a,ha,h1⟩ := hy.2 p (by simp [hT])
  obtain ⟨_,b,hb,h2⟩ := hy.2 q (by simp [hT])
  obtain ⟨_,c,hc,h3⟩ := hy.2 r (by simp [hT])
  exact ⟨a,b,c,⟨ha,Int.natAbs_eq_iff.mp h1⟩,⟨hb,Int.natAbs_eq_iff.mp h2⟩,
    ⟨hc,Int.natAbs_eq_iff.mp h3⟩⟩

theorem finset_rigidity {A : Finset ℤ} (hS : Sidon (fun m => m ∈ A))
    {T : Finset ℕ} {y z : ℤ} (hy : RealizesFin A T y)
    (hz : RealizesFin A T z) (hyz : y ≠ z) :
    ∃ (Q : Finset ℤ) (t : ℤ), Q ⊆ A ∧ Q.card = 4 ∧
      2*t = Q.sum (fun m => m) ∧
      (∀ w, RealizesFin A T w → w ∈ Q.image (fun m => t-m)) ∧
      ∃ d ∈ Q, T = LagTripleAt (t-d) (Q \ {d}) := by
  classical
  obtain ⟨p,q,r,hpq,hpr,hqr,hT⟩ := Finset.card_eq_three.mp hy.1
  have hp : (0:ℤ) < p := by exact_mod_cast (hy.2 p (by simp [hT])).1
  have hq : (0:ℤ) < q := by exact_mod_cast (hy.2 q (by simp [hT])).1
  have hr : (0:ℤ) < r := by exact_mod_cast (hy.2 r (by simp [hT])).1
  have hpq' : (p:ℤ) ≠ q := by exact_mod_cast hpq
  have hpr' : (p:ℤ) ≠ r := by exact_mod_cast hpr
  have hqr' : (q:ℤ) ≠ r := by exact_mod_cast hqr
  obtain ⟨h,hall⟩ := global_mirror_rigidity hS hyz hp hq hr hpq' hpr' hqr'
    (realizes_fin_triple hT hy) (realizes_fin_triple hT hz)
  let Q : Finset ℤ := {h.a,h.b,h.c,h.d}
  have hdQ : h.d ∈ Q := by simp [Q]
  have hQcard : Q.card = 4 := by
    simp [Q,h.ab,h.ac,h.ad,h.bc,h.bd,h.cd]
  have hQsub : Q ⊆ A := by
    intro m hm
    simp [Q] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact h.ma
    · exact h.mb
    · exact h.mc
    · exact h.md
  have hsum : 2*h.t = Q.sum (fun m => m) := by
    simp [Q,h.ab,h.ac,h.ad,h.bc,h.bd,h.cd]
    have hs := h.halfSum
    omega
  refine ⟨Q,h.t,hQsub,hQcard,hsum,?_,h.d,hdQ,?_⟩
  · intro w hw
    have hm := hall w (realizes_fin_triple hT hw)
    have hmQ : h.t-w ∈ Q := by simpa [Marks,Q] using hm
    exact Finset.mem_image.mpr ⟨h.t-w,hmQ,by omega⟩
  rw [← h.yMirror]
  let F := Q \ {h.d}
  have hF : F = {h.a,h.b,h.c} := by
    ext m
    simp only [F,Q,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    have had := h.ad
    have hbd := h.bd
    have hcd := h.cd
    omega
  have haF : h.a ∈ F := by simp [hF]
  have hbF : h.b ∈ F := by simp [hF]
  have hcF : h.c ∈ F := by simp [hF]
  have hin (n : ℕ) (hn : Signed (h.a-y) n ∨ Signed (h.b-y) n ∨ Signed (h.c-y) n) :
      n ∈ LagTripleAt y F := by
    unfold LagTripleAt
    rcases hn with hn | hn | hn
    · exact Finset.mem_image.mpr ⟨h.a,haF,Int.natAbs_eq_iff.mpr hn⟩
    · exact Finset.mem_image.mpr ⟨h.b,hbF,Int.natAbs_eq_iff.mpr hn⟩
    · exact Finset.mem_image.mpr ⟨h.c,hcF,Int.natAbs_eq_iff.mpr hn⟩
  have hsub : T ⊆ LagTripleAt y F := by
    intro n hn
    simp [hT] at hn
    rcases hn with rfl | rfl | rfl
    · exact hin _ h.yp
    · exact hin _ h.yq
    · exact hin _ h.yr
  have hcardF : F.card = 3 := by simp [hF,h.ab,h.ac,h.bc]
  have hcard : (LagTripleAt y F).card ≤ T.card := by
    unfold LagTripleAt
    calc
      _ ≤ F.card := Finset.card_image_le
      _ = T.card := hcardF.trans hy.1.symm
  exact Finset.eq_of_subset_of_card_le hsub hcard

#print axioms finset_rigidity


def QuartetTriple (A : Finset ℤ) (T : Finset ℕ) : Prop :=
  ∃ (Q : Finset ℤ) (d t : ℤ), Q ⊆ A ∧ Q.card = 4 ∧ d ∈ Q ∧
    2*t = Q.sum (fun m => m) ∧ T = LagTripleAt (t-d) (Q \ {d})

theorem order_quartet {Q : Finset ℤ} {d t : ℤ} {p q : ℕ}
    (hQcard : Q.card = 4) (hd : d ∈ Q) (ht : 2*t = Q.sum (fun m => m))
    (hpq : p ≠ q) (hp : p ∈ LagTripleAt (t-d) (Q \ {d}))
    (hq : q ∈ LagTripleAt (t-d) (Q \ {d})) :
    ∃ a b c, Q = {a,b,c,d} ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      2*t = a+b+c+d ∧ Signed (a-(t-d)) p ∧ Signed (b-(t-d)) q := by
  classical
  change p ∈ (Q \ {d}).image (fun m => (m-(t-d)).natAbs) at hp
  change q ∈ (Q \ {d}).image (fun m => (m-(t-d)).natAbs) at hq
  obtain ⟨a,ha,haLag⟩ := Finset.mem_image.mp hp
  obtain ⟨b,hb,hbLag⟩ := Finset.mem_image.mp hq
  have haQ := (Finset.mem_sdiff.mp ha).1
  have hbQ := (Finset.mem_sdiff.mp hb).1
  have had : a ≠ d := by simpa using (Finset.mem_sdiff.mp ha).2
  have hbd : b ≠ d := by simpa using (Finset.mem_sdiff.mp hb).2
  have hab : a ≠ b := by
    intro he
    apply hpq
    rw [← haLag, ← hbLag, he]
  have haE : a ∈ Q.erase d := Finset.mem_erase.mpr ⟨had,haQ⟩
  have hbE : b ∈ (Q.erase d).erase a :=
    Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_erase.mpr ⟨hbd,hbQ⟩⟩
  have hcard1 := Finset.card_erase_of_mem hd
  have hcard2 := Finset.card_erase_of_mem haE
  have hcard3 := Finset.card_erase_of_mem hbE
  have hpos : 0 < (((Q.erase d).erase a).erase b).card := by omega
  obtain ⟨c,hc⟩ := Finset.card_pos.mp hpos
  have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
  have hc2 := (Finset.mem_erase.mp hc).2
  have hac : a ≠ c := (Finset.mem_erase.mp hc2).1.symm
  have hc3 := (Finset.mem_erase.mp hc2).2
  have hcd : c ≠ d := (Finset.mem_erase.mp hc3).1
  have hcQ := (Finset.mem_erase.mp hc3).2
  have hsetcard : ({a,b,c,d} : Finset ℤ).card = 4 := by
    simp [hab,hac,had,hbc,hbd,hcd]
  have hsub : ({a,b,c,d} : Finset ℤ) ⊆ Q := by
    intro m hm
    simp at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact haQ
    · exact hbQ
    · exact hcQ
    · exact hd
  have hQeq : Q = {a,b,c,d} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hsum : 2*t = a+b+c+d := by
    rw [hQeq] at ht
    simp [hab,hac,had,hbc,hbd,hcd] at ht
    omega
  exact ⟨a,b,c,hQeq,hab,hac,had,hbc,hbd,hcd,hsum,Int.natAbs_eq_iff.mp haLag,
    Int.natAbs_eq_iff.mp hbLag⟩

theorem quartet_signature_fin {a b c d t : ℤ} {n : ℕ}
    (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) (ht : 2*t = a+b+c+d) :
    n ∈ LagTripleAt (t-d) (({a,b,c,d} : Finset ℤ) \ {d}) ↔ QuartetLags a b c d t n := by
  classical
  have hF : ({a,b,c,d} : Finset ℤ) \ {d} = {a,b,c} := by
    ext m
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
    omega
  rw [hF, quartet_lags_at_mirror ht]
  unfold LagTripleAt
  constructor
  · intro hn
    obtain ⟨m,hm,hmLag⟩ := Finset.mem_image.mp hn
    simp at hm
    rcases hm with rfl | rfl | rfl
    · exact Or.inl (Int.natAbs_eq_iff.mp hmLag)
    · exact Or.inr (Or.inl (Int.natAbs_eq_iff.mp hmLag))
    · exact Or.inr (Or.inr (Int.natAbs_eq_iff.mp hmLag))
  · rintro (hs | hs | hs)
    · exact Finset.mem_image.mpr ⟨a,by simp,Int.natAbs_eq_iff.mpr hs⟩
    · exact Finset.mem_image.mpr ⟨b,by simp,Int.natAbs_eq_iff.mpr hs⟩
    · exact Finset.mem_image.mpr ⟨c,by simp,Int.natAbs_eq_iff.mpr hs⟩

theorem quartet_pair_determines {A : Finset ℤ} (hS : Sidon (fun m => m ∈ A))
    {T T' : Finset ℕ} {p q : ℕ} (hpq : p ≠ q)
    (hT : QuartetTriple A T) (hT' : QuartetTriple A T')
    (hp : p ∈ T) (hq : q ∈ T) (hp' : p ∈ T') (hq' : q ∈ T') : T = T' := by
  classical
  obtain ⟨Q,d,t,hQA,hQcard,hd,ht,hTeq⟩ := hT
  obtain ⟨Q',d',t',hQA',hQcard',hd',ht',hTeq'⟩ := hT'
  rw [hTeq] at hp hq
  rw [hTeq'] at hp' hq'
  obtain ⟨a,b,c,hQeq,hab,hac,had,hbc,hbd,hcd,hSum,hp1,hq1⟩ :=
    order_quartet hQcard hd ht hpq hp hq
  obtain ⟨a',b',c',hQeq',hab',hac',had',hbc',hbd',hcd',hSum',hp1',hq1'⟩ :=
    order_quartet hQcard' hd' ht' hpq hp' hq'
  have ha : a ∈ A := hQA (by simp [hQeq])
  have hb : b ∈ A := hQA (by simp [hQeq])
  have hc : c ∈ A := hQA (by simp [hQeq])
  have ha' : a' ∈ A := hQA' (by simp [hQeq'])
  have hb' : b' ∈ A := hQA' (by simp [hQeq'])
  have hc' : c' ∈ A := hQA' (by simp [hQeq'])
  have hs := pair_determines_lag_signature hS ha hb hc (hQA hd) ha' hb' hc' (hQA' hd')
    hab hac had hcd hab' hac' had' hSum hSum' hp1 hq1 hp1' hq1'
  ext n
  rw [hTeq,hTeq',hQeq,hQeq',quartet_signature_fin had hbd hcd hSum,
    quartet_signature_fin had' hbd' hcd' hSum']
  exact hs n

#print axioms quartet_pair_determines


theorem hpair {A : Finset ℤ} (hS : Sidon (fun m => m ∈ A))
    {T T' P : Finset ℕ} (hT : QuartetTriple A T) (hT' : QuartetTriple A T')
    (hP : P.card = 2) (hsub : P ⊆ T) (hsub' : P ⊆ T') : T = T' := by
  obtain ⟨p,q,hpq,hPeq⟩ := Finset.card_eq_two.mp hP
  exact quartet_pair_determines hS hpq hT hT' (hsub (by simp [hPeq]))
    (hsub (by simp [hPeq])) (hsub' (by simp [hPeq])) (hsub' (by simp [hPeq]))

#print axioms hpair

end SidonLagSplit

namespace SidonLagSplit

/-- Reverse pair recovery: the two disjoint oriented difference owners construct
the center and all three signed lags, instead of presupposing a quartet. -/
theorem disjoint_owners_mirror {A : ℤ → Prop} (hS : Sidon A)
    {p q u v w z : ℤ} (hq : 0 < q) (hpq : q < p)
    (hu : A u) (hv : A v) (hw : A w) (hz : A z)
    (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z)
    (h1 : u-v = p+q) (h2 : w-z = p-q) :
    ∃ t r : ℤ, 2*t = u+v+w+z ∧ 0 < r ∧ r ≠ p ∧ r ≠ q ∧
      QuartetLags u v w z t p ∧ QuartetLags u v w z t q ∧
      QuartetLags u v w z t r := by
  let t : ℤ := (u+v+w+z)/2
  have ht : 2*t = u+v+w+z := by
    dsimp [t]
    omega
  have hU : u-(t-z) = q := by omega
  have hV : v-(t-z) = -p := by omega
  let e : ℤ := w-(t-z)
  have he : e ≠ 0 := by
    intro hzero
    have hsum : u+v = w+z := by dsimp [e] at hzero; omega
    rcases hS u v w z hu hv hw hz hsum with h | h
    · exact huw h.1
    · exact huz h.1
  have heq : e ≠ q := by dsimp [e]; omega
  have heqn : e ≠ -q := by dsimp [e]; omega
  have hep : e ≠ p := by dsimp [e]; omega
  have hepn : e ≠ -p := by dsimp [e]; omega
  let r : ℤ := if 0 ≤ e then e else -e
  have hr : 0 < r := by dsimp [r]; split_ifs <;> omega
  have hrp : r ≠ p := by dsimp [r]; split_ifs <;> omega
  have hrq : r ≠ q := by dsimp [r]; split_ifs <;> omega
  refine ⟨t,r,ht,hr,hrp,hrq,?_,?_,?_⟩
  · exact (quartet_lags_at_mirror ht).mpr (Or.inr (Or.inl (Or.inr hV)))
  · exact (quartet_lags_at_mirror ht).mpr (Or.inl (Or.inl hU))
  · apply (quartet_lags_at_mirror ht).mpr
    right; right
    change e = r ∨ e = -r
    dsimp [r]
    split_ifs <;> omega

open Finset

def reverseBloomA : Finset ℤ := {0,2,8,20,24,34}
def reverseBloomB : Finset ℤ := {0,2,16,22,26,34}

def reverseDifferenceOwners (A : Finset ℤ) (d : ℤ) : Finset (ℤ × ℤ) :=
  (A ×ˢ A).filter fun ab => ab.1 - ab.2 = d

def reverseDifferences (A : Finset ℤ) : Finset ℤ :=
  ((A ×ˢ A).filter fun ab => ab.2 < ab.1).image fun ab => ab.1-ab.2

def reverseLags : Finset ℕ := {1,5,17}

/-- The tested triple contains lag one, so every occurrence is at one of
the marked points shifted by plus or minus one. -/
def reverseOccurrences (A : Finset ℤ) : Finset ℤ :=
  ((A.image fun m => m+1) ∪ (A.image fun m => m-1)).filter
    fun y => reverseLags ⊆ LagTripleAt y A

theorem same_shadow_opposite_owner_incidence :
    reverseDifferences reverseBloomA = reverseDifferences reverseBloomB ∧
    (reverseDifferences reverseBloomA).card = 15 ∧
    reverseDifferenceOwners reverseBloomA 6 = {(8,2)} ∧
    reverseDifferenceOwners reverseBloomA 4 = {(24,20)} ∧
    reverseDifferenceOwners reverseBloomB 6 = {(22,16)} ∧
    reverseDifferenceOwners reverseBloomB 4 = {(26,22)} ∧
    Disjoint (reverseDifferences reverseBloomA) ({1,5,17} : Finset ℤ) ∧
    reverseOccurrences reverseBloomA = {3,7,19,25} ∧
    reverseOccurrences reverseBloomB = {17} := by decide

#print axioms disjoint_owners_mirror
#print axioms same_shadow_opposite_owner_incidence

end SidonLagSplit
