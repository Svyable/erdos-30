/-
Erdos #30: location-sensitive transport at a genuine hole.
Finite unconditional statements only. No uniform defect, coefficient,
or resolution claim. Core Lean, no Mathlib imports.
-/
namespace HoleTailTransport

def IsSidonSum (A : Int → Prop) : Prop :=
  ∀ a b c d, A a → A b → A c → A d →
    a + b = c + d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

structure Row where
  parent : Int
  left : Int
  right : Int

def ValidRow (A : Int → Prop) (x : Int) (r : Row) : Prop :=
  A r.parent ∧ A r.left ∧ A r.right ∧ x + r.parent = r.left + r.right

def rowChildren (r : Row) : List Int :=
  if r.left = r.right then [r.left] else [r.left, r.right]

def parents (rs : List Row) : List Int := rs.map Row.parent

def children (rs : List Row) : List Int := rs.flatMap rowChildren

def parentAt (A : Int → Prop) (x a : Int) : Prop :=
  A a ∧ ∃ c d, A c ∧ A d ∧ x + a = c + d

def childAt (A : Int → Prop) (x c : Int) : Prop :=
  A c ∧ ∃ a d, A a ∧ A d ∧ x + a = c + d

def Complete (A : Int → Prop) (x : Int) (rs : List Row) : Prop :=
  ∀ a, parentAt A x a → a ∈ parents rs

theorem mem_rowChildren {r : Row} {c : Int} :
    c ∈ rowChildren r ↔ c = r.left ∨ c = r.right := by
  unfold rowChildren
  split <;> simp_all

theorem rowChildren_nodup (r : Row) : (rowChildren r).Nodup := by
  unfold rowChildren
  split <;> simp_all

/-- A child at a genuine hole has a unique parent, even across rows. -/
theorem child_parent_unique {A : Int → Prop} (hs : IsSidonSum A)
    {x a b c d e : Int} (hx : ¬ A x)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d) (he : A e)
    (h1 : x + a = c + d) (h2 : x + b = c + e) : a = b := by
  rcases hs a e b d ha he hb hd (by omega) with h | h
  · exact h.1
  · have hxc : x = c := by omega
    exact False.elim (hx (hxc ▸ hc))

theorem child_witness {A : Int → Prop} {x c : Int} {r : Row}
    (hr : ValidRow A x r) (hc : c ∈ rowChildren r) :
    A c ∧ ∃ d, A d ∧ x + r.parent = c + d := by
  rcases mem_rowChildren.mp hc with h | h
  · subst c
    exact ⟨hr.2.1, r.right, hr.2.2.1, hr.2.2.2⟩
  · subst c
    exact ⟨hr.2.2.1, r.left, hr.2.1, by have := hr.2.2.2; omega⟩

theorem shared_child_same_parent {A : Int → Prop} (hs : IsSidonSum A)
    {x c : Int} (hx : ¬ A x) {r s : Row}
    (hr : ValidRow A x r) (hsr : ValidRow A x s)
    (hc : c ∈ rowChildren r) (hcs : c ∈ rowChildren s) :
    r.parent = s.parent := by
  obtain ⟨hac, d, hd, h1⟩ := child_witness hr hc
  obtain ⟨_, e, he, h2⟩ := child_witness hsr hcs
  exact child_parent_unique hs hx hr.1 hsr.1 hac hd he h1 h2

/-- Distinct parent rows use disjoint actual child labels; diagonals are
counted once within a row. This is genuine Sidon geometry. -/
theorem children_nodup {A : Int → Prop} (hs : IsSidonSum A)
    {x : Int} (hx : ¬ A x) (rs : List Row)
    (hv : ∀ r ∈ rs, ValidRow A x r) (hp : (parents rs).Nodup) :
    (children rs).Nodup := by
  induction rs with
  | nil => simp [children]
  | cons r rs ih =>
    have hr : ValidRow A x r := hv r (by simp)
    have hv' : ∀ s ∈ rs, ValidRow A x s := by
      intro s h
      exact hv s (by simp [h])
    have hp' : ¬ r.parent ∈ parents rs ∧ (parents rs).Nodup := by
      exact List.nodup_cons.mp (by simpa [parents] using hp)
    change (rowChildren r ++ children rs).Nodup
    refine List.nodup_append.mpr ⟨rowChildren_nodup r, ih hv' hp'.2, ?_⟩
    intro c hc d hd heq
    subst d
    obtain ⟨s, hsr, hcs⟩ := List.mem_flatMap.mp (show c ∈ rs.flatMap rowChildren from hd)
    have hpar := shared_child_same_parent hs hx hr (hv' s hsr) hc hcs
    exact hp'.1 (List.mem_map.mpr ⟨s, hsr, hpar.symm⟩)

theorem childAt_mem_children {A : Int → Prop} (hs : IsSidonSum A)
    {x c : Int} {rs : List Row}
    (hv : ∀ r ∈ rs, ValidRow A x r) (hcomplete : Complete A x rs)
    (hc : childAt A x c) : c ∈ children rs := by
  obtain ⟨hac, a, d, haa, had, heq⟩ := hc
  have hpar : a ∈ parents rs := hcomplete a ⟨haa, c, d, hac, had, heq⟩
  obtain ⟨r, hr, hpa⟩ := List.mem_map.mp (show a ∈ rs.map Row.parent from hpar)
  have hvr := hv r hr
  have he : c + d = r.left + r.right := by
    have h := hvr.2.2.2
    omega
  have hchild : c ∈ rowChildren r := by
    rcases hs c d r.left r.right hac had hvr.2.1 hvr.2.2.1 he with h | h
    · exact mem_rowChildren.mpr (Or.inl h.1)
    · exact mem_rowChildren.mpr (Or.inr h.1)
  exact List.mem_flatMap.mpr ⟨r, hr, hchild⟩

def minus (xs ys : List Int) : List Int :=
  xs.filter (fun a => !(ys.contains a))

def common (xs ys : List Int) : List Int :=
  xs.filter (fun a => ys.contains a)

/-- A listed protected parent cannot have its centered lag realized by
ANY pair of actual marks. Completeness is essential for this step. -/
theorem protected_lag_missing {A : Int → Prop} (hs : IsSidonSum A)
    {x a : Int} {rs : List Row}
    (hv : ∀ r ∈ rs, ValidRow A x r) (hcomplete : Complete A x rs)
    (ha : a ∈ minus (parents rs) (children rs)) :
    ∀ u v, A u → A v → u - v ≠ a - x := by
  have hm := List.mem_filter.mp ha
  obtain ⟨r, hr, hpa⟩ := List.mem_map.mp (show a ∈ rs.map Row.parent from hm.1)
  have haa : A a := hpa ▸ (hv r hr).1
  intro u v hu hvv heq
  have hchild : childAt A x a := ⟨haa, u, v, hu, hvv, by omega⟩
  have hm' : a ∈ children rs := childAt_mem_children hs hv hcomplete hchild
  simp at hm
  exact hm.2 hm'

/-- Positive centered tail, cut at L. -/
def tail (x L a : Int) : Int := max (a - x - L) 0

/-- Exact loss on mixed-side rows; zero on same-side rows. -/
def loss (x L : Int) (r : Row) : Int :=
  min (max (x - r.left) 0) (tail x L r.right) +
  min (max (x - r.right) 0) (tail x L r.left)

def mass (w : Int → Int) (xs : List Int) : Int := (xs.map w).sum

def totalLoss (x L : Int) (rs : List Row) : Int :=
  (rs.map (loss x L)).sum

theorem row_transport (x L : Int) (hL : 0 ≤ L) (r : Row)
    (hr : x + r.parent = r.left + r.right) :
    tail x L r.parent + loss x L r ≥ mass (tail x L) (rowChildren r) := by
  by_cases h : r.left = r.right
  · simp [rowChildren, h, mass, tail, loss]
    omega
  · simp [rowChildren, h, mass, tail, loss]
    omega

theorem mass_append (w : Int → Int) (xs ys : List Int) :
    mass w (xs ++ ys) = mass w xs + mass w ys := by
  simp [mass, List.map_append, List.sum_append]

theorem mass_cons (w : Int → Int) (a : Int) (xs : List Int) :
    mass w (a :: xs) = w a + mass w xs := by
  simp [mass]

theorem rows_transport (x L : Int) (hL : 0 ≤ L) (rs : List Row)
    (hv : ∀ r ∈ rs, x + r.parent = r.left + r.right) :
    mass (tail x L) (parents rs) + totalLoss x L rs ≥
      mass (tail x L) (children rs) := by
  induction rs with
  | nil => simp [mass, parents, children, totalLoss]
  | cons r rs ih =>
    have hr := row_transport x L hL r (hv r (by simp))
    have hi := ih (fun s hs => hv s (by simp [hs]))
    change mass (tail x L) (r.parent :: parents rs) +
      (loss x L r + totalLoss x L rs) ≥
      mass (tail x L) (rowChildren r ++ children rs)
    rw [mass_cons, mass_append]
    omega

theorem mass_split (w : Int → Int) (xs ys : List Int) :
    mass w xs = mass w (minus xs ys) + mass w (common xs ys) := by
  induction xs with
  | nil => simp [mass, minus, common]
  | cons a xs ih =>
    simp only [minus, common, List.filter_cons] at *
    by_cases h : a ∈ ys <;> simp [h, mass_cons] at * <;> omega

theorem mass_perm (w : Int → Int) {xs ys : List Int} (h : xs.Perm ys) :
    mass w xs = mass w ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simp [mass_cons, ih]
  | swap a b l => simp [mass_cons]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem common_mass (w : Int → Int) {xs ys : List Int}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    mass w (common xs ys) = mass w (common ys xs) := by
  have hxs : (common xs ys).Nodup := List.filter_sublist.nodup hx
  have hys : (common ys xs).Nodup := List.filter_sublist.nodup hy
  apply mass_perm w
  apply (List.perm_ext_iff_of_nodup hxs hys).mpr
  intro a
  simp only [common, List.mem_filter, List.contains_iff_mem]
  exact and_comm

/-- The finite actual-hole transport inequality. Intersection masses
cancel exactly because no actual child or parent label is repeated. -/
theorem protected_tail_transport {A : Int → Prop} (hs : IsSidonSum A)
    {x L : Int} (hx : ¬ A x) (hL : 0 ≤ L) (rs : List Row)
    (hv : ∀ r ∈ rs, ValidRow A x r) (hp : (parents rs).Nodup) :
    mass (tail x L) (minus (parents rs) (children rs)) + totalLoss x L rs ≥
      mass (tail x L) (minus (children rs) (parents rs)) := by
  have hc := children_nodup hs hx rs hv hp
  have hrow := rows_transport x L hL rs (fun r hr => (hv r hr).2.2.2)
  have hpSplit := mass_split (tail x L) (parents rs) (children rs)
  have hcSplit := mass_split (tail x L) (children rs) (parents rs)
  have hcomm := common_mass (tail x L) hp hc
  omega

/-- At a positive missing translation t, positive-tail rows have
distinct positive lag charges across all base marks b; the diagonal
a=b automatically has zero tail. -/
theorem translated_positive_charge_unique {A : Int → Prop} (hs : IsSidonSum A)
    {t a b c d : Int} (ht : 0 < t)
    (ha : A a) (hb : A b) (hc : A c) (hd : A d)
    (hpos : 0 < a - (b + t))
    (heq : a - (b + t) = c - (d + t)) : a = c ∧ b = d := by
  rcases hs a d c b ha hd hc hb (by omega) with h | h
  · exact ⟨h.1, h.2.symm⟩
  · omega

theorem diagonal_tail_zero (b t L : Int) (ht : 0 < t) (hL : 0 ≤ L) :
    tail (b + t) L b = 0 := by
  unfold tail
  omega

#print axioms HoleTailTransport.child_parent_unique
#print axioms HoleTailTransport.children_nodup
#print axioms HoleTailTransport.childAt_mem_children
#print axioms HoleTailTransport.protected_lag_missing
#print axioms HoleTailTransport.row_transport
#print axioms HoleTailTransport.rows_transport
#print axioms HoleTailTransport.protected_tail_transport
#print axioms HoleTailTransport.translated_positive_charge_unique
#print axioms HoleTailTransport.diagonal_tail_zero


/-! ## Fixed-shift aggregate and located transition budget -/

def lagWeight (L d : Int) : Int := max (d - L) 0

def positiveParents (x L : Int) (rs : List Row) : List Int :=
  (minus (parents rs) (children rs)).filter (fun a => decide (L < a - x))

def chargeLags (x L : Int) (rs : List Row) : List Int :=
  (positiveParents x L rs).map (fun a => a - x)

def net (x L : Int) (rs : List Row) : Int :=
  max (mass (tail x L) (minus (children rs) (parents rs)) - totalLoss x L rs) 0

theorem mass_nonneg (w : Int → Int) (xs : List Int) (hw : ∀ a, 0 ≤ w a) :
    0 ≤ mass w xs := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih => rw [mass_cons]; have := hw a; omega

theorem mass_subset_le (w : Int → Int) {xs ys : List Int}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (hsub : ∀ a ∈ xs, a ∈ ys) (hw : ∀ a, 0 ≤ w a) :
    mass w xs ≤ mass w ys := by
  have h1 : common xs ys = xs := by
    apply List.filter_eq_self.mpr
    intro a ha
    exact List.contains_iff_mem.mpr (hsub a ha)
  have h2 := common_mass w hx hy
  rw [h1] at h2
  have h3 := mass_split w ys xs
  have h4 := mass_nonneg w (minus ys xs) hw
  omega

theorem tail_filter_mass (x L : Int) (xs : List Int) :
    mass (tail x L) xs =
      mass (tail x L) (xs.filter (fun a => decide (L < a - x))) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : L < a - x
    · simp [h, mass_cons, ih]
    · have hz : tail x L a = 0 := by unfold tail; omega
      simp [h, mass_cons, ih, hz]

theorem charge_mass (x L : Int) (rs : List Row) :
    mass (lagWeight L) (chargeLags x L rs) =
      mass (tail x L) (minus (parents rs) (children rs)) := by
  rw [tail_filter_mass]
  simp [mass, chargeLags, positiveParents, List.map_map, Function.comp_def, lagWeight]
  rfl

theorem protected_mem_mark {A : Int → Prop} {x a : Int} {rs : List Row}
    (hv : ∀ r ∈ rs, ValidRow A x r)
    (ha : a ∈ minus (parents rs) (children rs)) : A a := by
  obtain ⟨r, hr, he⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  exact he ▸ (hv r hr).1

theorem charge_witness {x L d : Int} {rs : List Row}
    (hd : d ∈ chargeLags x L rs) :
    ∃ a, a ∈ minus (parents rs) (children rs) ∧ L < a - x ∧ d = a - x := by
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hd
  obtain ⟨hm, hl⟩ := List.mem_filter.mp ha
  exact ⟨a, hm, of_decide_eq_true hl, he.symm⟩

theorem charge_nodup (x L : Int) (rs : List Row) (hp : (parents rs).Nodup) :
    (chargeLags x L rs).Nodup := by
  have h1 : (positiveParents x L rs).Nodup :=
    List.filter_sublist.nodup (List.filter_sublist.nodup hp)
  exact List.Pairwise.map (fun a : Int => a - x)
    (fun a b h he => h (by omega : a = b)) h1

theorem net_le_charge {A : Int → Prop} (hs : IsSidonSum A)
    {x L : Int} (hx : ¬ A x) (hL : 0 ≤ L) (rs : List Row)
    (hv : ∀ r ∈ rs, ValidRow A x r) (hp : (parents rs).Nodup) :
    net x L rs ≤ mass (lagWeight L) (chargeLags x L rs) := by
  rw [charge_mass]
  have h1 := protected_tail_transport hs hx hL rs hv hp
  have h2 := mass_nonneg (tail x L) (minus (parents rs) (children rs))
    (fun a => by unfold tail; omega)
  unfold net
  omega

def allCharges (B : List Int) (t L : Int) (rows : Int → List Row) : List Int :=
  B.flatMap (fun b => chargeLags (b+t) L (rows b))

def allNet (B : List Int) (t L : Int) (rows : Int → List Row) : Int :=
  mass (fun b => net (b+t) L (rows b)) B

theorem allCharges_nodup {A : Int → Prop} (hs : IsSidonSum A)
    {t L : Int} (ht : 0 < t) (hL : 0 ≤ L) (B : List Int)
    (rows : Int → List Row) (hn : B.Nodup)
    (hB : ∀ b ∈ B, A b)
    (hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow A (b+t) r)
    (hp : ∀ b ∈ B, (parents (rows b)).Nodup) :
    (allCharges B t L rows).Nodup := by
  induction B with
  | nil => simp [allCharges]
  | cons b B ih =>
    have hb := hB b (by simp)
    have hnb := List.nodup_cons.mp hn
    have htail := ih hnb.2
      (fun d hd => hB d (by simp [hd]))
      (fun d hd => hv d (by simp [hd]))
      (fun d hd => hp d (by simp [hd]))
    change (chargeLags (b+t) L (rows b) ++ allCharges B t L rows).Nodup
    refine List.nodup_append.mpr ⟨charge_nodup _ _ _ (hp b (by simp)), htail, ?_⟩
    intro z hz w hw he
    subst w
    obtain ⟨d, hd, hdz⟩ := List.mem_flatMap.mp hw
    obtain ⟨a, ha, hal, hza⟩ := charge_witness hz
    obtain ⟨c, hc, _, hzc⟩ := charge_witness hdz
    have haa := protected_mem_mark (hv b (by simp)) ha
    have hcc := protected_mem_mark (hv d (by simp [hd])) hc
    have hdA := hB d (by simp [hd])
    have howner := translated_positive_charge_unique hs ht haa hb hcc hdA
      (by omega) (by omega)
    exact hnb.1 (howner.2 ▸ hd)

theorem allNet_le_charges {A : Int → Prop} (hs : IsSidonSum A)
    {t L : Int} (hL : 0 ≤ L) (B : List Int) (rows : Int → List Row)
    (hhole : ∀ b ∈ B, ¬ A (b+t))
    (hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow A (b+t) r)
    (hp : ∀ b ∈ B, (parents (rows b)).Nodup) :
    allNet B t L rows ≤ mass (lagWeight L) (allCharges B t L rows) := by
  induction B with
  | nil => simp [allNet, allCharges, mass]
  | cons b B ih =>
    have h1 := net_le_charge hs (hhole b (by simp)) hL (rows b)
      (hv b (by simp)) (hp b (by simp))
    have h2 := ih (fun d hd => hhole d (by simp [hd]))
      (fun d hd => hv d (by simp [hd])) (fun d hd => hp d (by simp [hd]))
    change mass (fun b => net (b+t) L (rows b)) (b::B) ≤
      mass (lagWeight L) (chargeLags (b+t) L (rows b) ++ allCharges B t L rows)
    rw [mass_cons, mass_append]
    change allNet B t L rows ≤ _ at h2
    change net (b+t) L (rows b) + allNet B t L rows ≤ _
    omega

def diffList (As : List Int) : List Int :=
  As.flatMap (fun a => As.map (fun b => a-b))

def shiftedLocatedLags (As B : List Int) (t : Int) : List Int :=
  B.flatMap (fun b => As.map (fun a => a-(b+t)))

def transitionLags (As B : List Int) (t : Int) (W : Nat) : List Int :=
  ((List.range (W+1)).map (fun n : Nat => (n : Int))).filter
    (fun d => decide (0 < d) && !(diffList As).contains d &&
      (shiftedLocatedLags As B t).contains d)

theorem transition_nodup (As B : List Int) (t : Int) (W : Nat) :
    (transitionLags As B t W).Nodup := by
  apply List.filter_sublist.nodup
  exact List.Pairwise.map (fun n : Nat => (n : Int))
    (fun a b h he => h (by omega : a = b)) List.nodup_range

theorem transition_mem {As B : List Int} {t d : Int} {W : Nat}
    (hpos : 0 < d) (hle : d ≤ (W : Int))
    (hmiss : d ∉ diffList As) (hloc : d ∈ shiftedLocatedLags As B t) :
    d ∈ transitionLags As B t W := by
  have hr : d.toNat ∈ List.range (W+1) := List.mem_range.mpr (by omega)
  have hm : d ∈ (List.range (W+1)).map (fun n : Nat => (n : Int)) :=
    List.mem_map.mpr ⟨d.toNat, hr, Int.toNat_of_nonneg (by omega)⟩
  exact List.mem_filter.mpr ⟨hm, by simp [hpos, hmiss, hloc]⟩

/-- Every packed charge is a missing lag whose shifted owner actually lies
in the chosen base family, not merely an abstract unspent slot. -/
theorem charge_mem_transition {As B : List Int} (hs : IsSidonSum (fun a => a ∈ As))
    {t L M : Int} {W : Nat} (hL : 0 ≤ L)
    (hmax : ∀ a ∈ As, a ≤ M)
    (hedge : ∀ b ∈ B, M-(W : Int) ≤ b+t)
    (rows : Int → List Row)
    (hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow (fun a => a ∈ As) (b+t) r)
    (hc : ∀ b ∈ B, Complete (fun a => a ∈ As) (b+t) (rows b))
    {d : Int} (hd : d ∈ allCharges B t L rows) :
    d ∈ transitionLags As B t W := by
  obtain ⟨b, hb, hbd⟩ := List.mem_flatMap.mp hd
  obtain ⟨a, ha, hal, hda⟩ := charge_witness hbd
  have haa := protected_mem_mark (hv b hb) ha
  have hmiss : d ∉ diffList As := by
    intro hm
    obtain ⟨u, hu, hd'⟩ := List.mem_flatMap.mp hm
    obtain ⟨v, hvv, huv⟩ := List.mem_map.mp hd'
    exact protected_lag_missing hs (hv b hb) (hc b hb) ha u v hu hvv (by omega)
  have hloc : d ∈ shiftedLocatedLags As B t :=
    List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨a, haa, hda.symm⟩⟩
  have hupper := hmax a haa
  have hedge' := hedge b hb
  exact transition_mem (by omega) (by omega) hmiss hloc

/-- Full finite summed theorem, with an explicitly enumerable located
transition budget. No asymptotic profile hypothesis. -/
theorem located_transition_packing {As B : List Int} (hs : IsSidonSum (fun a => a ∈ As))
    {t L M : Int} {W : Nat} (ht : 0 < t) (hL : 0 ≤ L)
    (hmiss : t ∉ diffList As) (hn : B.Nodup) (hB : ∀ b ∈ B, b ∈ As)
    (hmax : ∀ a ∈ As, a ≤ M) (hedge : ∀ b ∈ B, M-(W : Int) ≤ b+t)
    (rows : Int → List Row)
    (hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow (fun a => a ∈ As) (b+t) r)
    (hp : ∀ b ∈ B, (parents (rows b)).Nodup)
    (hc : ∀ b ∈ B, Complete (fun a => a ∈ As) (b+t) (rows b)) :
    allNet B t L rows ≤ mass (lagWeight L) (transitionLags As B t W) := by
  have hhole : ∀ b ∈ B, b+t ∉ As := by
    intro b hb h
    apply hmiss
    exact List.mem_flatMap.mpr ⟨b+t, h, List.mem_map.mpr ⟨b, hB b hb, by omega⟩⟩
  have h1 := allNet_le_charges hs hL B rows hhole hv hp
  have h2 := allCharges_nodup hs ht hL B rows hn hB hv hp
  have h3 := transition_nodup As B t W
  have h4 := mass_subset_le (lagWeight L) h2 h3
    (fun d hd => charge_mem_transition hs hL hmax hedge rows hv hc hd)
    (fun d => by unfold lagWeight; omega)
  exact Int.le_trans h1 h4

#print axioms HoleTailTransport.charge_mass
#print axioms HoleTailTransport.allCharges_nodup
#print axioms HoleTailTransport.allNet_le_charges
#print axioms HoleTailTransport.charge_mem_transition
#print axioms HoleTailTransport.located_transition_packing


/-- At zero cut the sole slack beyond mixed-side cancellation comes
from counting diagonal children only once. -/
def diagonalLoss (x : Int) (r : Row) : Int :=
  if r.left = r.right then tail x 0 r.left else 0

def diagonalMass (x : Int) (rs : List Row) : Int :=
  (rs.map (diagonalLoss x)).sum

theorem row_zero_exact (x : Int) (r : Row)
    (hr : x + r.parent = r.left + r.right) :
    tail x 0 r.parent + loss x 0 r =
      mass (tail x 0) (rowChildren r) + diagonalLoss x r := by
  by_cases h : r.left = r.right
  · simp [rowChildren, h, mass, tail, loss, diagonalLoss]
    omega
  · simp [rowChildren, h, mass, tail, loss, diagonalLoss]
    omega

theorem rows_zero_exact (x : Int) (rs : List Row)
    (hv : ∀ r ∈ rs, x + r.parent = r.left + r.right) :
    mass (tail x 0) (parents rs) + totalLoss x 0 rs =
      mass (tail x 0) (children rs) + diagonalMass x rs := by
  induction rs with
  | nil => simp [mass, parents, children, totalLoss, diagonalMass]
  | cons r rs ih =>
    have hr := row_zero_exact x r (hv r (by simp))
    have hi := ih (fun s hs => hv s (by simp [hs]))
    change mass (tail x 0) (r.parent :: parents rs) +
      (loss x 0 r + totalLoss x 0 rs) =
      mass (tail x 0) (rowChildren r ++ children rs) +
      (diagonalLoss x r + diagonalMass x rs)
    rw [mass_cons, mass_append]
    omega

/-- This identity exposes the exact source of zero-cut transport:
protected mass minus diagonal loss. It is not a separate source of
asymptotic demand. -/
theorem net_zero_exact {A : Int → Prop} (hs : IsSidonSum A)
    {x : Int} (hx : ¬ A x) (rs : List Row)
    (hv : ∀ r ∈ rs, ValidRow A x r) (hp : (parents rs).Nodup) :
    net x 0 rs =
      max (mass (lagWeight 0) (chargeLags x 0 rs) - diagonalMass x rs) 0 := by
  have hc := children_nodup hs hx rs hv hp
  have hrow := rows_zero_exact x rs (fun r hr => (hv r hr).2.2.2)
  have hpSplit := mass_split (tail x 0) (parents rs) (children rs)
  have hcSplit := mass_split (tail x 0) (children rs) (parents rs)
  have hcomm := common_mass (tail x 0) hp hc
  rw [charge_mass]
  unfold net
  omega

/-- Complete non-repeating parent enumerations always exist for a finite
list. No choice of witnesses is treated as an extra structural assumption. -/
theorem complete_rows_on_list (A : Int → Prop) (x : Int) (xs : List Int)
    (hn : xs.Nodup) :
    ∃ rs : List Row, (parents rs).Nodup ∧
      (∀ r ∈ rs, ValidRow A x r) ∧
      (∀ a ∈ parents rs, a ∈ xs) ∧
      (∀ a ∈ xs, parentAt A x a → a ∈ parents rs) := by
  classical
  induction xs with
  | nil => exact ⟨[], by simp [parents], by simp, by simp [parents], by simp⟩
  | cons a xs ih =>
    obtain ⟨rs, hp, hv, hsub, hc⟩ := ih (List.nodup_cons.mp hn).2
    by_cases ha : parentAt A x a
    · obtain ⟨haa, c, d, hca, hda, he⟩ := ha
      let r : Row := ⟨a,c,d⟩
      have hnot : a ∉ parents rs := fun hm => (List.nodup_cons.mp hn).1 (hsub a hm)
      refine ⟨r::rs, ?_, ?_, ?_, ?_⟩
      · change (a :: parents rs).Nodup
        exact List.nodup_cons.mpr ⟨hnot,hp⟩
      · intro s hs
        rcases List.mem_cons.mp hs with h | h
        · subst s
          exact ⟨haa,hca,hda,he⟩
        · exact hv s h
      · intro b hb
        change b ∈ a :: parents rs at hb
        rcases List.mem_cons.mp hb with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (hsub b h))
      · intro b hb hparent
        change b ∈ a :: parents rs
        rcases List.mem_cons.mp hb with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons.mpr (Or.inr (hc b h hparent))
    · refine ⟨rs,hp,hv,?_,?_⟩
      · intro b hb
        exact List.mem_cons.mpr (Or.inr (hsub b hb))
      · intro b hb hparent
        rcases List.mem_cons.mp hb with h | h
        · subst b
          exact False.elim (ha hparent)
        · exact hc b h hparent

theorem complete_rows_exists (As : List Int) (hn : As.Nodup) (x : Int) :
    ∃ rs : List Row, (parents rs).Nodup ∧
      (∀ r ∈ rs, ValidRow (fun a => a ∈ As) x r) ∧
      Complete (fun a => a ∈ As) x rs := by
  obtain ⟨rs,hp,hv,_,hc⟩ := complete_rows_on_list (fun a => a ∈ As) x As hn
  exact ⟨rs,hp,hv,fun a h => hc a h.1 h⟩

noncomputable def actualRows (As : List Int) (hn : As.Nodup) (x : Int) : List Row :=
  Classical.choose (complete_rows_exists As hn x)

theorem actualRows_spec (As : List Int) (hn : As.Nodup) (x : Int) :
    (parents (actualRows As hn x)).Nodup ∧
      (∀ r ∈ actualRows As hn x, ValidRow (fun a => a ∈ As) x r) ∧
      Complete (fun a => a ∈ As) x (actualRows As hn x) :=
  Classical.choose_spec (complete_rows_exists As hn x)

/-- The located transition bound for actual finite Sidon sets, with
complete rows generated by the proved finite enumeration lemma. -/
theorem actual_located_transition_packing {As B : List Int}
    (hs : IsSidonSum (fun a => a ∈ As)) (hAs : As.Nodup)
    {t L M : Int} {W : Nat} (ht : 0 < t) (hL : 0 ≤ L)
    (hmiss : t ∉ diffList As) (hn : B.Nodup) (hB : ∀ b ∈ B, b ∈ As)
    (hmax : ∀ a ∈ As, a ≤ M) (hedge : ∀ b ∈ B, M-(W : Int) ≤ b+t) :
    allNet B t L (fun b => actualRows As hAs (b+t)) ≤
      mass (lagWeight L) (transitionLags As B t W) := by
  apply located_transition_packing hs ht hL hmiss hn hB hmax hedge
  · intro b _
    exact (actualRows_spec As hAs (b+t)).2.1
  · intro b _
    exact (actualRows_spec As hAs (b+t)).1
  · intro b _
    exact (actualRows_spec As hAs (b+t)).2.2

#print axioms HoleTailTransport.row_zero_exact
#print axioms HoleTailTransport.net_zero_exact
#print axioms HoleTailTransport.complete_rows_exists
#print axioms HoleTailTransport.actual_located_transition_packing

end HoleTailTransport
