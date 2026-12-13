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


/-! ## Double-spend obstruction for fixed missing shifts -/

structure ShiftRow where
  a : Int
  b : Int
  c : Int
  e : Int

structure ShiftValid (A : Int → Prop) (t : Int) (r : ShiftRow) : Prop where
  ha : A r.a
  hb : A r.b
  hc : A r.c
  he : A r.e
  gap : t < r.a - r.b
  ordered : r.c ≤ r.e
  sum_eq : r.a + r.b + t = r.c + r.e

def MissingShift (A : Int → Prop) (t : Int) : Prop :=
  ∀ u v, A u → A v → u - v ≠ t

def pairPerm (u v a b : Int) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

theorem pairPerm_marks {A : Int → Prop} {u v a b : Int}
    (h : pairPerm u v a b) (ha : A a) (hb : A b) : A u ∧ A v := by
  rcases h with h | h
  · exact ⟨h.1 ▸ ha, h.2 ▸ hb⟩
  · exact ⟨h.1 ▸ hb, h.2 ▸ ha⟩

theorem sorted_pairPerm_unique {u v a b c e : Int}
    (hab : a ≤ b) (hce : c ≤ e)
    (h1 : pairPerm u v a b) (h2 : pairPerm u v c e) :
    a = c ∧ b = e := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

theorem difference_owner_nonzero {A : Int → Prop} (hs : IsSidonSum A)
    {u v p q : Int} (hu : A u) (hv : A v) (hp : A p) (hq : A q)
    (hn : u - v ≠ 0) (he : u - v = p - q) : u = p ∧ v = q := by
  rcases hs u q p v hu hq hp hv (by omega) with h | h
  · exact ⟨h.1,h.2.symm⟩
  · omega

def crossSlots (r : ShiftRow) : List Int :=
  if r.c = r.e then [r.c-r.b]
  else if r.b < r.c then [r.c-r.b,r.e-r.b]
  else [r.e-r.b,r.e-r.a]

def crossView (r : ShiftRow) (u v w z : Int) : Prop :=
  pairPerm u w r.c r.e ∧ pairPerm v z r.b r.a

theorem slot_view {A : Int → Prop} {t : Int} {r : ShiftRow}
    (ht : 0 < t) (hr : ShiftValid A t r) {k : Int} (hk : k ∈ crossSlots r) :
    0 < k ∧ ∃ u v w z, crossView r u v w z ∧ k = u-v ∧ t-k = w-z := by
  have hgap := hr.gap
  have horder := hr.ordered
  have hsum := hr.sum_eq
  have hc : k = r.c-r.b ∨ k = r.e-r.b ∨ k = r.e-r.a := by
    unfold crossSlots at hk
    split at hk
    · simp at hk
      exact Or.inl hk
    · split at hk <;> simp at hk <;> omega
  refine ⟨?_,?_⟩
  · unfold crossSlots at hk
    split at hk
    · rename_i h
      simp at hk
      omega
    · rename_i h
      split at hk <;> simp at hk <;> omega
  · rcases hc with hc | hc | hc
    · exact ⟨r.c,r.b,r.e,r.a,⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,hc,by omega⟩
    · exact ⟨r.e,r.b,r.c,r.a,⟨Or.inr ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,hc,by omega⟩
    · exact ⟨r.e,r.a,r.c,r.b,⟨Or.inr ⟨rfl,rfl⟩,Or.inr ⟨rfl,rfl⟩⟩,hc,by omega⟩

theorem crossSlots_nodup {A : Int → Prop} {t : Int} {r : ShiftRow}
    (ht : 0 < t) (hr : ShiftValid A t r) : (crossSlots r).Nodup := by
  have hgap := hr.gap
  unfold crossSlots
  split
  · simp
  · rename_i h
    split <;> simp <;> omega

/-- A slot and its complementary slot recover both ordered owners.
This forces the entire row, even when one of the child sums is diagonal. -/
theorem shared_cross_slot_same_row {A : Int → Prop} (hs : IsSidonSum A)
    {t : Int} (ht : 0 < t) (hm : MissingShift A t) {r s : ShiftRow}
    (hr : ShiftValid A t r) (hsv : ShiftValid A t s)
    {k : Int} (hkr : k ∈ crossSlots r) (hks : k ∈ crossSlots s) : r = s := by
  obtain ⟨hk,u,v,w,z,hview,heq,hcomp⟩ := slot_view ht hr hkr
  obtain ⟨_,u',v',w',z',hview',heq',hcomp'⟩ := slot_view ht hsv hks
  have hu := pairPerm_marks hview.1 hr.hc hr.he
  have hv := pairPerm_marks hview.2 hr.hb hr.ha
  have hu' := pairPerm_marks hview'.1 hsv.hc hsv.he
  have hv' := pairPerm_marks hview'.2 hsv.hb hsv.ha
  have hn : t-k ≠ 0 := by
    intro h
    exact hm u v hu.1 hv.1 (by omega)
  obtain ⟨h1,h2⟩ := difference_owner_nonzero hs hu.1 hv.1 hu'.1 hv'.1 (by omega) (by omega)
  obtain ⟨h3,h4⟩ := difference_owner_nonzero hs hu.2 hv.2 hu'.2 hv'.2 (by omega) (by omega)
  have hpc : pairPerm u w s.c s.e := by simpa [h1,h3] using hview'.1
  have hpb : pairPerm v z s.b s.a := by simpa [h2,h4] using hview'.2
  obtain ⟨hc,he⟩ := sorted_pairPerm_unique hr.ordered hsv.ordered hview.1 hpc
  obtain ⟨hb,ha⟩ := sorted_pairPerm_unique
    (by have := hr.gap; omega) (by have := hsv.gap; omega) hview.2 hpb
  cases r
  cases s
  simp_all

def allCrossSlots (rs : List ShiftRow) : List Int := rs.flatMap crossSlots

theorem allCrossSlots_nodup {A : Int → Prop} (hs : IsSidonSum A)
    {t : Int} (ht : 0 < t) (hm : MissingShift A t) (rs : List ShiftRow)
    (hn : rs.Nodup) (hv : ∀ r ∈ rs, ShiftValid A t r) :
    (allCrossSlots rs).Nodup := by
  induction rs with
  | nil => simp [allCrossSlots]
  | cons r rs ih =>
    have hr := hv r (by simp)
    have hnt := List.nodup_cons.mp hn
    have hv' : ∀ s ∈ rs, ShiftValid A t s := fun s h => hv s (by simp [h])
    change (crossSlots r ++ allCrossSlots rs).Nodup
    refine List.nodup_append.mpr ⟨crossSlots_nodup ht hr,ih hnt.2 hv',?_⟩
    intro k hk l hl hkl
    subst l
    obtain ⟨s,hsr,hks⟩ := List.mem_flatMap.mp hl
    have he := shared_cross_slot_same_row hs ht hm hr (hv' s hsr) hk hks
    exact hnt.1 (he ▸ hsr)

def complementSlots (E : List Int) (t : Int) (W : Nat) : List Int :=
  ((List.range (W+1)).map (fun n : Nat => (n : Int))).filter
    (fun k => decide (0 < k) && (diffList E).contains k &&
      (diffList E).contains (t-k))

theorem complementSlots_nodup (E : List Int) (t : Int) (W : Nat) :
    (complementSlots E t W).Nodup := by
  apply List.filter_sublist.nodup
  exact List.Pairwise.map (fun n : Nat => (n : Int))
    (fun a b h he => h (by omega : a = b)) List.nodup_range

theorem slot_mem_complement {E : List Int} {t : Int} {W : Nat} {r : ShiftRow}
    (ht : 0 < t) (hr : ShiftValid (fun a => a ∈ E) t r)
    (hw : ∀ u ∈ E, ∀ v ∈ E, u-v ≤ (W : Int))
    {k : Int} (hk : k ∈ crossSlots r) : k ∈ complementSlots E t W := by
  obtain ⟨hpos,u,v,w,z,hview,heq,hcomp⟩ := slot_view ht hr hk
  have hu := pairPerm_marks hview.1 hr.hc hr.he
  have hv := pairPerm_marks hview.2 hr.hb hr.ha
  have hle := hw u hu.1 v hv.1
  have hmem : k ∈ diffList E :=
    List.mem_flatMap.mpr ⟨u,hu.1,List.mem_map.mpr ⟨v,hv.1,heq.symm⟩⟩
  have hc : t-k ∈ diffList E :=
    List.mem_flatMap.mpr ⟨w,hu.2,List.mem_map.mpr ⟨z,hv.2,hcomp.symm⟩⟩
  have hn : k.toNat ∈ List.range (W+1) := List.mem_range.mpr (by omega)
  have hR : k ∈ (List.range (W+1)).map (fun n : Nat => (n : Int)) :=
    List.mem_map.mpr ⟨k.toNat,hn,Int.toNat_of_nonneg (by omega)⟩
  exact List.mem_filter.mpr ⟨hR,by simp [hpos,hmem,hc]⟩

def slotDemand (r : ShiftRow) : Int := if r.c = r.e then 1 else 2

def diagonalBonus (r : ShiftRow) : Int := if r.c = r.e then r.c-r.b else 0

theorem row_slot_count (r : ShiftRow) :
    mass (fun _ => 1) (crossSlots r) = slotDemand r := by
  unfold crossSlots slotDemand
  split
  · simp [mass]
  · split <;> simp [mass]

theorem row_slot_weight {A : Int → Prop} {t : Int} (ht : 0 < t)
    {r : ShiftRow} (hr : ShiftValid A t r) :
    r.a-r.b+t ≤ mass id (crossSlots r) + diagonalBonus r := by
  have he := hr.sum_eq
  have hg := hr.gap
  unfold crossSlots diagonalBonus
  split
  · rename_i h
    simp [mass,h]
    omega
  · rename_i h
    split <;> simp [mass] <;> omega

theorem cross_count_sum (rs : List ShiftRow) :
    (rs.map slotDemand).sum = mass (fun _ => 1) (allCrossSlots rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change slotDemand r + (rs.map slotDemand).sum =
      mass (fun _ => 1) (crossSlots r ++ allCrossSlots rs)
    rw [mass_append,row_slot_count,ih]

theorem cross_weight_sum {A : Int → Prop} {t : Int} (ht : 0 < t)
    (rs : List ShiftRow) (hv : ∀ r ∈ rs, ShiftValid A t r) :
    (rs.map (fun r => r.a-r.b+t)).sum ≤
      mass id (allCrossSlots rs) + (rs.map diagonalBonus).sum := by
  induction rs with
  | nil => simp [mass,allCrossSlots]
  | cons r rs ih =>
    have h1 := row_slot_weight ht (hv r (by simp))
    have h2 := ih (fun s hs => hv s (by simp [hs]))
    change r.a-r.b+t + (rs.map (fun r => r.a-r.b+t)).sum ≤
      mass id (crossSlots r ++ allCrossSlots rs) +
        (diagonalBonus r + (rs.map diagonalBonus).sum)
    rw [mass_append]
    omega

/-- Actual complementary owner inventory pays for two positive slots per
non-diagonal row and one per diagonal row, without inter-row reuse. -/
theorem complement_count_packing {A E : List Int} {t : Int} {W : Nat}
    (hs : IsSidonSum (fun a => a ∈ A)) (ht : 0 < t)
    (hm : MissingShift (fun a => a ∈ A) t)
    (hE : ∀ a ∈ E, a ∈ A)
    (hw : ∀ u ∈ E, ∀ v ∈ E, u-v ≤ (W : Int))
    (rs : List ShiftRow) (hn : rs.Nodup)
    (hv : ∀ r ∈ rs, ShiftValid (fun a => a ∈ E) t r) :
    (rs.map slotDemand).sum ≤ mass (fun _ => 1) (complementSlots E t W) := by
  have hvA : ∀ r ∈ rs, ShiftValid (fun a => a ∈ A) t r := by
    intro r hr
    obtain ⟨ha,hb,hc,he,hg,ho,hsum⟩ := hv r hr
    exact ⟨hE _ ha,hE _ hb,hE _ hc,hE _ he,hg,ho,hsum⟩
  have hnd := allCrossSlots_nodup hs ht hm rs hn hvA
  rw [cross_count_sum]
  apply mass_subset_le _ hnd (complementSlots_nodup E t W) _ (fun _ => by decide)
  intro k hk
  obtain ⟨r,hr,hkr⟩ := List.mem_flatMap.mp hk
  exact slot_mem_complement ht (hv r hr) hw hkr

theorem complement_weight_packing {A E : List Int} {t : Int} {W : Nat}
    (hs : IsSidonSum (fun a => a ∈ A)) (ht : 0 < t)
    (hm : MissingShift (fun a => a ∈ A) t)
    (hE : ∀ a ∈ E, a ∈ A)
    (hw : ∀ u ∈ E, ∀ v ∈ E, u-v ≤ (W : Int))
    (rs : List ShiftRow) (hn : rs.Nodup)
    (hv : ∀ r ∈ rs, ShiftValid (fun a => a ∈ E) t r) :
    (rs.map (fun r => r.a-r.b+t)).sum ≤
      mass id (complementSlots E t W) + (rs.map diagonalBonus).sum := by
  have hvA : ∀ r ∈ rs, ShiftValid (fun a => a ∈ A) t r := by
    intro r hr
    obtain ⟨ha,hb,hc,he,hg,ho,hsum⟩ := hv r hr
    exact ⟨hE _ ha,hE _ hb,hE _ hc,hE _ he,hg,ho,hsum⟩
  have hnd := allCrossSlots_nodup hs ht hm rs hn hvA
  have hsub : ∀ k ∈ allCrossSlots rs, k ∈ complementSlots E t W := by
    intro k hk
    obtain ⟨r,hr,hkr⟩ := List.mem_flatMap.mp hk
    exact slot_mem_complement ht (hv r hr) hw hkr
  have h1 := cross_weight_sum ht rs hv
  -- id is not nonnegative on all integers, so use its positive part on
  -- these two positive-slot lists.
  have h2 := mass_subset_le (fun k => max k 0) hnd
    (complementSlots_nodup E t W) hsub (fun k => by omega)
  have hp1 : ∀ k ∈ allCrossSlots rs, 0 ≤ k := by
    intro k hk
    obtain ⟨r,hr,hkr⟩ := List.mem_flatMap.mp hk
    have hp := (slot_view ht (hv r hr) hkr).1
    omega
  have hp2 : ∀ k ∈ complementSlots E t W, 0 ≤ k := by
    intro k hk
    have h := (List.mem_filter.mp hk).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    omega
  have heq : ∀ xs : List Int, (∀ k ∈ xs, 0 ≤ k) →
      mass (fun k => max k 0) xs = mass id xs := by
    intro xs hpos
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [mass_cons,mass_cons,ih (fun k hk => hpos k (by simp [hk]))]
      have ha := hpos a (by simp)
      simp [Int.max_def]
      omega
  rw [heq _ hp1,heq _ hp2] at h2
  omega

#print axioms HoleTailTransport.difference_owner_nonzero
#print axioms HoleTailTransport.slot_view
#print axioms HoleTailTransport.shared_cross_slot_same_row
#print axioms HoleTailTransport.allCrossSlots_nodup
#print axioms HoleTailTransport.slot_mem_complement
#print axioms HoleTailTransport.row_slot_weight
#print axioms HoleTailTransport.complement_count_packing
#print axioms HoleTailTransport.complement_weight_packing


/-- Diagonal rows have a unique child center: the old pair is fixed by
its sum 2c-t and the strict order of its endpoints. -/
theorem diagonal_child_unique {A : Int → Prop} (hs : IsSidonSum A)
    {t : Int} (ht : 0 < t) {r s : ShiftRow}
    (hr : ShiftValid A t r) (hsv : ShiftValid A t s)
    (h1 : r.c = r.e) (h2 : s.c = s.e) (hc : r.c = s.c) : r = s := by
  have hrSum := hr.sum_eq
  have hsSum := hsv.sum_eq
  have hg1 := hr.gap
  have hg2 := hsv.gap
  have he := hs r.a r.b s.a s.b hr.ha hr.hb hsv.ha hsv.hb (by omega)
  have hab : r.a = s.a ∧ r.b = s.b := by
    rcases he with h | h
    · exact h
    · omega
  cases r
  cases s
  simp_all

def diagonalChildren (rs : List ShiftRow) : List Int :=
  (rs.filter (fun r => decide (r.c = r.e))).map ShiftRow.c

def possibleDiagonal (E : List Int) (t : Int) : List Int :=
  E.filter (fun c => E.any (fun a => E.any (fun b =>
    decide (t < a-b ∧ a+b+t = 2*c))))

theorem diagonalChildren_nodup {A : Int → Prop} (hs : IsSidonSum A)
    {t : Int} (ht : 0 < t) (rs : List ShiftRow) (hn : rs.Nodup)
    (hv : ∀ r ∈ rs, ShiftValid A t r) : (diagonalChildren rs).Nodup := by
  induction rs with
  | nil => simp [diagonalChildren]
  | cons r rs ih =>
    have hnt := List.nodup_cons.mp hn
    have hr := hv r (by simp)
    have hv' : ∀ s ∈ rs, ShiftValid A t s := fun s h => hv s (by simp [h])
    have hi := ih hnt.2 hv'
    by_cases h : r.c = r.e
    · have heq : diagonalChildren (r::rs) = r.c :: diagonalChildren rs := by
        simp [diagonalChildren,h]
      rw [heq]
      refine List.nodup_cons.mpr ⟨?_,hi⟩
      intro hm
      obtain ⟨s,hsr,hc⟩ := List.mem_map.mp hm
      obtain ⟨hmem,hdiag⟩ := List.mem_filter.mp hsr
      have hre := diagonal_child_unique hs ht hr (hv' s hmem)
        h (of_decide_eq_true hdiag) hc.symm
      exact hnt.1 (hre ▸ hmem)
    · have heq : diagonalChildren (r::rs) = diagonalChildren rs := by
        simp [diagonalChildren,h]
      rw [heq]
      exact hi

theorem diagonal_mem_possible {E : List Int} {t : Int} {rs : List ShiftRow}
    (hv : ∀ r ∈ rs, ShiftValid (fun a => a ∈ E) t r)
    {c : Int} (hc : c ∈ diagonalChildren rs) : c ∈ possibleDiagonal E t := by
  obtain ⟨r,hr,hc'⟩ := List.mem_map.mp hc
  obtain ⟨hr',hdiag⟩ := List.mem_filter.mp hr
  have h := hv r hr'
  have hd : r.c = r.e := of_decide_eq_true hdiag
  have hs := h.sum_eq
  refine List.mem_filter.mpr ⟨hc' ▸ h.hc,?_⟩
  exact List.any_eq_true.mpr ⟨r.a,h.ha,List.any_eq_true.mpr
    ⟨r.b,h.hb,by exact decide_eq_true_eq.mpr ⟨h.gap,by omega⟩⟩⟩

theorem row_count_diagonal_identity (rs : List ShiftRow) :
    2*(rs.length : Int) =
      (rs.map slotDemand).sum + mass (fun _ => 1) (diagonalChildren rs) := by
  induction rs with
  | nil => decide
  | cons r rs ih =>
    by_cases h : r.c = r.e
    · have heq : diagonalChildren (r::rs) = r.c :: diagonalChildren rs := by
        simp [diagonalChildren,h]
      rw [heq,mass_cons]
      simp [slotDemand,h] at *
      omega
    · have heq : diagonalChildren (r::rs) = diagonalChildren rs := by
        simp [diagonalChildren,h]
      rw [heq]
      simp [slotDemand,h] at *
      omega

/-- The diagonal correction is computed from the endpoint set, not from
the (unknown) actual protected row count. -/
theorem complement_capacity {A E : List Int} {t : Int} {W : Nat}
    (hs : IsSidonSum (fun a => a ∈ A)) (ht : 0 < t)
    (hm : MissingShift (fun a => a ∈ A) t)
    (hE : ∀ a ∈ E, a ∈ A) (hEn : E.Nodup)
    (hw : ∀ u ∈ E, ∀ v ∈ E, u-v ≤ (W : Int))
    (rs : List ShiftRow) (hn : rs.Nodup)
    (hv : ∀ r ∈ rs, ShiftValid (fun a => a ∈ E) t r) :
    2*(rs.length : Int) ≤ mass (fun _ => 1) (complementSlots E t W) +
      mass (fun _ => 1) (possibleDiagonal E t) := by
  have hvA : ∀ r ∈ rs, ShiftValid (fun a => a ∈ A) t r := by
    intro r hr
    obtain ⟨ha,hb,hc,he,hg,ho,hsum⟩ := hv r hr
    exact ⟨hE _ ha,hE _ hb,hE _ hc,hE _ he,hg,ho,hsum⟩
  have h1 := complement_count_packing hs ht hm hE hw rs hn hv
  have h2 := mass_subset_le (fun _ => 1) (diagonalChildren_nodup hs ht rs hn hvA)
    (show (possibleDiagonal E t).Nodup from List.filter_sublist.nodup hEn)
    (fun c hc => diagonal_mem_possible hv hc) (fun _ => by decide)
  have h3 := row_count_diagonal_identity rs
  omega

def endpointList (A : List Int) (M : Int) (W : Nat) : List Int :=
  A.filter (fun a => decide (M-2*(W : Int) ≤ a))

theorem endpointList_mem {A : List Int} {M a : Int} {W : Nat} :
    a ∈ endpointList A M W ↔ a ∈ A ∧ M-2*(W : Int) ≤ a := by
  simp [endpointList]

/-- Every positive protected charge from the previous construction has
all four witnesses inside the actual terminal interval of width 2W. -/
theorem protected_charge_lifts {As B : List Int} {t L M : Int} {W : Nat}
    (ht : 0 < t) (htW : t ≤ (W : Int)) (hL : 0 ≤ L)
    (hB : ∀ b ∈ B, b ∈ As) (hmax : ∀ a ∈ As, a ≤ M)
    (hedge : ∀ b ∈ B, M-(W : Int) ≤ b+t)
    (rows : Int → List Row)
    (hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow (fun a => a ∈ As) (b+t) r)
    {d : Int} (hd : d ∈ allCharges B t L rows) :
    ∃ r : ShiftRow, ShiftValid (fun a => a ∈ endpointList As M W) t r ∧
      r.a-r.b-t = d := by
  obtain ⟨b,hb,hbd⟩ := List.mem_flatMap.mp hd
  obtain ⟨a,ha,hal,hda⟩ := charge_witness hbd
  obtain ⟨r,hr,hpa⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  have hvr := hv b hb r hr
  have haa := protected_mem_mark (hv b hb) ha
  have hbb := hB b hb
  have hbound := hedge b hb
  have hcl := hvr.2.1
  have her := hvr.2.2.1
  have hsum := hvr.2.2.2
  have hmaxc := hmax r.left hcl
  have hmaxe := hmax r.right her
  have haE : a ∈ endpointList As M W := endpointList_mem.mpr ⟨haa,by omega⟩
  have hbE : b ∈ endpointList As M W := endpointList_mem.mpr ⟨hbb,by omega⟩
  have hcE : r.left ∈ endpointList As M W := endpointList_mem.mpr ⟨hcl,by omega⟩
  have heE : r.right ∈ endpointList As M W := endpointList_mem.mpr ⟨her,by omega⟩
  by_cases horder : r.left ≤ r.right
  · refine ⟨⟨a,b,r.left,r.right⟩,⟨haE,hbE,hcE,heE,?_,horder,?_⟩,?_⟩
    · change t < a-b
      omega
    · change a+b+t = r.left+r.right
      omega
    · change a-b-t = d
      omega
  · refine ⟨⟨a,b,r.right,r.left⟩,⟨haE,hbE,heE,hcE,?_,?_,?_⟩,?_⟩
    · change t < a-b
      omega
    · change r.right ≤ r.left
      omega
    · change a+b+t = r.right+r.left
      omega
    · change a-b-t = d
      omega

theorem lift_charge_list (t : Int) (Q : ShiftRow → Prop) (ds : List Int)
    (h : ∀ d ∈ ds, ∃ r, Q r ∧ r.a-r.b-t = d) :
    ∃ rs : List ShiftRow, rs.map (fun r => r.a-r.b-t) = ds ∧
      ∀ r ∈ rs, Q r := by
  induction ds with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons d ds ih =>
    obtain ⟨r,hr,he⟩ := h d (by simp)
    obtain ⟨rs,hmap,hv⟩ := ih (fun e he => h e (by simp [he]))
    refine ⟨r::rs,by simp [he,hmap],?_⟩
    intro s hs
    rcases List.mem_cons.mp hs with hh | hh
    · exact hh.symm ▸ hr
    · exact hv s hh

/-- Actual protected charges of PR #75 must satisfy a second capacity:
the positive complementary difference inventory of the terminal marks.
No assumed lower supply or list of witnesses occurs in the statement. -/
theorem protected_charge_complement_capacity {As B : List Int}
    (hs : IsSidonSum (fun a => a ∈ As)) (hAs : As.Nodup)
    {t L M : Int} {W : Nat} (ht : 0 < t) (htW : t ≤ (W : Int)) (hL : 0 ≤ L)
    (hm : t ∉ diffList As) (hBn : B.Nodup) (hB : ∀ b ∈ B, b ∈ As)
    (hmax : ∀ a ∈ As, a ≤ M) (hedge : ∀ b ∈ B, M-(W : Int) ≤ b+t) :
    2*((allCharges B t L (fun b => actualRows As hAs (b+t))).length : Int) ≤
      mass (fun _ => 1) (complementSlots (endpointList As M W) t (2*W)) +
      mass (fun _ => 1) (possibleDiagonal (endpointList As M W) t) := by
  let rows := fun b => actualRows As hAs (b+t)
  let E := endpointList As M W
  have hv : ∀ b ∈ B, ∀ r ∈ rows b, ValidRow (fun a => a ∈ As) (b+t) r :=
    fun b _ => (actualRows_spec As hAs (b+t)).2.1
  have hp : ∀ b ∈ B, (parents (rows b)).Nodup :=
    fun b _ => (actualRows_spec As hAs (b+t)).1
  have hn := allCharges_nodup hs ht hL B rows hBn hB hv hp
  obtain ⟨rs,hmap,hvalid⟩ := lift_charge_list t
    (ShiftValid (fun a => a ∈ E) t) (allCharges B t L rows)
    (fun d hd => protected_charge_lifts ht htW hL hB hmax hedge rows hv hd)
  have hndmap : (rs.map (fun r => r.a-r.b-t)).Nodup := by
    rw [hmap]
    exact hn
  have hnd : rs.Nodup := by
    apply List.Pairwise.imp _ (List.pairwise_map.mp hndmap)
    intro u v hne he
    exact hne (congrArg (fun r : ShiftRow => r.a-r.b-t) he)
  have hm' : MissingShift (fun a => a ∈ As) t := by
    intro u v hu hv' he
    exact hm (List.mem_flatMap.mpr ⟨u,hu,List.mem_map.mpr ⟨v,hv',he⟩⟩)
  have hE : ∀ a ∈ E, a ∈ As := fun a ha => (endpointList_mem.mp ha).1
  have hEn : E.Nodup := List.filter_sublist.nodup hAs
  have hw : ∀ u ∈ E, ∀ v ∈ E, u-v ≤ ((2*W : Nat) : Int) := by
    intro u hu v hv'
    have h1 := hmax u (hE u hu)
    have h2 := (endpointList_mem.mp hv').2
    omega
  have hcap := complement_capacity hs ht hm' hE hEn hw rs hnd hvalid
  have hlength := congrArg List.length hmap
  rw [List.length_map] at hlength
  change 2*((allCharges B t L rows).length : Int) ≤
    mass (fun _ => 1) (complementSlots E t (2*W)) +
    mass (fun _ => 1) (possibleDiagonal E t)
  rw [← hlength]
  exact hcap

#print axioms HoleTailTransport.diagonal_child_unique
#print axioms HoleTailTransport.complement_capacity
#print axioms HoleTailTransport.protected_charge_lifts
#print axioms HoleTailTransport.protected_charge_complement_capacity


/-! ## Endpoint supply is anti-monotone under interior extensions -/

def ProtectedAt (A : Int → Prop) (x a : Int) : Prop :=
  parentAt A x a ∧ ¬ childAt A x a

def terminalPred (A : Int → Prop) (M W : Int) : Int → Prop :=
  fun a => A a ∧ M-2*W ≤ a

theorem parent_localization {A : Int → Prop} {M W x a : Int}
    (hmax : ∀ z, A z → z ≤ M) (_hW : 0 ≤ W)
    (hx : M-W ≤ x) (ha : x < a) :
    parentAt A x a ↔ parentAt (terminalPred A M W) x a := by
  constructor
  · rintro ⟨haa,c,e,hc,he,hsum⟩
    have h1 := hmax c hc
    have h2 := hmax e he
    exact ⟨⟨haa,by omega⟩,c,e,⟨hc,by omega⟩,⟨he,by omega⟩,hsum⟩
  · rintro ⟨haa,c,e,hc,he,hsum⟩
    exact ⟨haa.1,c,e,hc.1,he.1,hsum⟩

theorem protected_localization {A : Int → Prop} {M W x a : Int}
    (hmax : ∀ z, A z → z ≤ M) (hW : 0 ≤ W)
    (hx : M-W ≤ x) (ha : x < a) :
    ProtectedAt A x a ↔
      parentAt (terminalPred A M W) x a ∧ MissingShift A (a-x) := by
  constructor
  · rintro ⟨hp,hchild⟩
    refine ⟨(parent_localization hmax hW hx ha).mp hp,?_⟩
    intro u v hu hv he
    exact hchild ⟨hp.1,u,v,hu,hv,by omega⟩
  · rintro ⟨hp,hm⟩
    refine ⟨(parent_localization hmax hW hx ha).mpr hp,?_⟩
    rintro ⟨_,u,v,hu,hv,he⟩
    exact hm u v hu hv (by omega)

/-- Once the terminal interval is fixed, adding marks strictly below it
can only remove positive protected parents; the sum witnesses are local. -/
theorem protected_antitone_same_terminal {A A' : Int → Prop} {M W x a : Int}
    (hsub : ∀ z, A z → A' z)
    (hmax : ∀ z, A z → z ≤ M) (hmax' : ∀ z, A' z → z ≤ M)
    (hterm : ∀ z, M-2*W ≤ z → (A' z ↔ A z))
    (hW : 0 ≤ W) (hx : M-W ≤ x) (ha : x < a)
    (hp : ProtectedAt A' x a) : ProtectedAt A x a := by
  obtain ⟨hp',hm⟩ := (protected_localization hmax' hW hx ha).mp hp
  apply (protected_localization hmax hW hx ha).mpr
  refine ⟨?_,?_⟩
  · obtain ⟨haa,c,e,hc,he,hce⟩ := hp'
    exact ⟨⟨(hterm a haa.2).mp haa.1,haa.2⟩,c,e,
      ⟨(hterm c hc.2).mp hc.1,hc.2⟩,⟨(hterm e he.2).mp he.1,he.2⟩,hce⟩
  · intro u v hu hv
    exact hm u v (hsub _ hu) (hsub _ hv)

def UniquePositiveOwners (A : Int → Prop) : Prop :=
  ∀ a b c e, A a → A b → A c → A e →
    b < a → a-b = c-e → a = c ∧ b = e

theorem sidon_iff_positive_owners (A : Int → Prop) :
    IsSidonSum A ↔ UniquePositiveOwners A := by
  constructor
  · intro hs a b c e ha hb hc he hab hgap
    exact difference_owner_nonzero hs ha hb hc he (by omega) hgap
  · intro hs a b c e ha hb hc he hsum
    by_cases h1 : a = c
    · exact Or.inl ⟨h1,by omega⟩
    · by_cases h2 : c < a
      · obtain ⟨h3,h4⟩ := hs a c e b ha hc he hb h2 (by omega)
        exact Or.inr ⟨h3,h4.symm⟩
      · obtain ⟨h3,h4⟩ := hs c a b e hc ha hb he (by omega) (by omega)
        exact Or.inr ⟨h4,h3.symm⟩

def addRemotePair (A : Int → Prop) (p d : Int) : Int → Prop :=
  fun a => A a ∨ a = p ∨ a = p+d

theorem remote_positive_pair_cases {A : Int → Prop} {lo p d u v : Int}
    (hlow : ∀ z, A z → lo ≤ z) (hd : 0 < d) (hsep : p+d < lo)
    (hu : addRemotePair A p d u) (hv : addRemotePair A p d v) (h : v < u) :
    (A u ∧ A v) ∨ (u = p+d ∧ v = p) ∨
      (A u ∧ (v = p ∨ v = p+d)) := by
  rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv
  · exact Or.inl ⟨hu,hv⟩
  · exact Or.inr (Or.inr ⟨hu,Or.inl hv⟩)
  · exact Or.inr (Or.inr ⟨hu,Or.inr hv⟩)
  · have := hlow v hv
    omega
  · omega
  · omega
  · have := hlow v hv
    omega
  · exact Or.inr (Or.inl ⟨hu,hv⟩)
  · omega

theorem remote_pair_sidon {A : Int → Prop} {lo hi p d : Int}
    (hs : IsSidonSum A) (hlo : ∀ z, A z → lo ≤ z)
    (hhi : ∀ z, A z → z ≤ hi) (hd : 0 < d) (hm : MissingShift A d)
    (hsep : p+d < lo)
    (hspan : hi-lo < lo-(p+d)) (hlarge : d < lo-(p+d)) :
    IsSidonSum (addRemotePair A p d) := by
  apply (sidon_iff_positive_owners _).mpr
  intro a b c e ha hb hc he hpos hdiff
  have hpos' : e < c := by omega
  rcases remote_positive_pair_cases hlo hd hsep ha hb hpos with h1 | h1 | h1 <;>
    rcases remote_positive_pair_cases hlo hd hsep hc he hpos' with h2 | h2 | h2
  · exact difference_owner_nonzero hs h1.1 h1.2 h2.1 h2.2 (by omega) hdiff
  · exact False.elim (hm a b h1.1 h1.2 (by omega))
  · have ha' := hhi a h1.1
    have hb' := hlo b h1.2
    have hc' := hlo c h2.1
    rcases h2.2 with h | h <;> omega
  · exact False.elim (hm c e h2.1 h2.2 (by omega))
  · omega
  · have hc' := hlo c h2.1
    rcases h2.2 with h | h <;> omega
  · have ha' := hlo a h1.1
    have hc' := hhi c h2.1
    have he' := hlo e h2.2
    rcases h1.2 with h | h <;> omega
  · have ha' := hlo a h1.1
    rcases h1.2 with h | h <;> omega
  · rcases h1.2 with h1' | h1' <;> rcases h2.2 with h2' | h2'
    · omega
    · exact False.elim (hm c a h2.1 h1.1 (by omega))
    · exact False.elim (hm a c h1.1 h2.1 (by omega))
    · omega

theorem remote_pair_preserves_missing {A : Int → Prop} {lo p d t : Int}
    (hlo : ∀ z, A z → lo ≤ z) (hd : 0 < d) (ht : 0 < t)
    (hdt : d ≠ t) (hm : MissingShift A t)
    (hsep : p+d < lo) (hfar : t < lo-(p+d)) :
    MissingShift (addRemotePair A p d) t := by
  intro u v hu hv he
  have hpos : v < u := by omega
  rcases remote_positive_pair_cases hlo hd hsep hu hv hpos with h | h | h
  · exact hm u v h.1 h.2 he
  · exact hdt (by omega)
  · have hlow := hlo u h.1
    rcases h.2 with h' | h' <;> omega

def Occupied (A : Int → Prop) (d : Int) : Prop :=
  ∃ u v, A u ∧ A v ∧ u-v = d

/-- Any finite list of positive requested lags other than t can be
realized in a bounded Sidon extension, preserving the missing shift t
and every mark above a prescribed cut. There is NO uniform diameter
control; the construction can go arbitrarily far to the left. -/
theorem fill_lags_below_cut (A : Int → Prop) (lo hi cut t : Int)
    (hs : IsSidonSum A) (hlo : ∀ z, A z → lo ≤ z)
    (hhi : ∀ z, A z → z ≤ hi) (ht : 0 < t) (hm : MissingShift A t)
    (ds : List Int) (hd : ∀ d ∈ ds, 0 < d ∧ d ≠ t) :
    ∃ A' : Int → Prop, ∃ lo' : Int,
      IsSidonSum A' ∧ MissingShift A' t ∧
      (∀ z, A' z → lo' ≤ z ∧ z ≤ hi) ∧
      (∀ z, A z → A' z) ∧
      (∀ z, cut ≤ z → (A' z ↔ A z)) ∧
      (∀ d ∈ ds, Occupied A' d) := by
  classical
  induction ds generalizing A lo with
  | nil =>
    exact ⟨A,lo,hs,hm,fun z hz => ⟨hlo z hz,hhi z hz⟩,
      fun _ h => h,fun _ _ => Iff.rfl,by simp⟩
  | cons d ds ih =>
    have hd' := hd d (by simp)
    have hds : ∀ q ∈ ds, 0 < q ∧ q ≠ t := fun q h => hd q (by simp [h])
    by_cases hocc : Occupied A d
    · obtain ⟨A',lo',hs',hm',hb',hsub,hcut,hfill⟩ :=
        ih A lo hs hlo hhi hm hds
      refine ⟨A',lo',hs',hm',hb',hsub,hcut,?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with hq | hq
      · subst q
        obtain ⟨u,v,hu,hv,he⟩ := hocc
        exact ⟨u,v,hsub u hu,hsub v hv,he⟩
      · exact hfill q hq
    · have hmiss : MissingShift A d := by
        intro u v hu hv he
        exact hocc ⟨u,v,hu,hv,he⟩
      let p := min cut (min lo hi) - (max (hi-lo) (max d t)) - d - 1
      have hsep : p+d < lo := by dsimp [p]; omega
      have hspan : hi-lo < lo-(p+d) := by dsimp [p]; omega
      have hlarge : d < lo-(p+d) := by dsimp [p]; omega
      have hfar : t < lo-(p+d) := by dsimp [p]; omega
      have hbelow : p+d < cut := by dsimp [p]; omega
      have hbelowHi : p+d < hi := by dsimp [p]; omega
      let A₁ := addRemotePair A p d
      have hs₁ := remote_pair_sidon hs hlo hhi hd'.1 hmiss hsep hspan hlarge
      have hm₁ := remote_pair_preserves_missing hlo hd'.1 ht hd'.2 hm hsep hfar
      have hlo₁ : ∀ z, A₁ z → p ≤ z := by
        intro z hz
        rcases hz with hz | hz | hz
        · have := hlo z hz
          omega
        · omega
        · omega
      have hhi₁ : ∀ z, A₁ z → z ≤ hi := by
        intro z hz
        rcases hz with hz | hz | hz
        · exact hhi z hz
        · omega
        · omega
      obtain ⟨A',lo',hs',hm',hb',hsub,hcut,hfill⟩ :=
        ih A₁ p hs₁ hlo₁ hhi₁ hm₁ hds
      refine ⟨A',lo',hs',hm',hb',fun z hz => hsub z (Or.inl hz),?_,?_⟩
      · intro z hz
        rw [hcut z hz]
        constructor
        · intro hz'
          rcases hz' with hz' | hz' | hz'
          · exact hz'
          · omega
          · omega
        · exact Or.inl
      · intro q hq
        rcases List.mem_cons.mp hq with hq | hq
        · subst q
          exact ⟨p+d,p,hsub _ (Or.inr (Or.inr rfl)),
            hsub _ (Or.inr (Or.inl rfl)),by omega⟩
        · exact hfill q hq

/-- Fill all short lags except t. This removes every positive protected
parent lag except t, with the terminal interval unchanged. This is an
obstruction to endpoint-only supply, not to a fixed-diameter profile. -/
theorem suppress_short_protection (A : Int → Prop) (lo hi cut t : Int) (W : Nat)
    (hs : IsSidonSum A) (hlo : ∀ z, A z → lo ≤ z)
    (hhi : ∀ z, A z → z ≤ hi) (ht : 0 < t) (hm : MissingShift A t) :
    ∃ A' : Int → Prop, ∃ lo' : Int,
      IsSidonSum A' ∧ MissingShift A' t ∧
      (∀ z, A' z → lo' ≤ z ∧ z ≤ hi) ∧
      (∀ z, A z → A' z) ∧
      (∀ z, cut ≤ z → (A' z ↔ A z)) ∧
      (∀ x a, ProtectedAt A' x a → 0 < a-x → a-x ≤ (W : Int) → a-x = t) := by
  let ds := ((List.range (W+1)).map (fun n : Nat => (n : Int))).filter
    (fun d => decide (0 < d ∧ d ≠ t))
  have hd : ∀ d ∈ ds, 0 < d ∧ d ≠ t := by
    intro d h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  obtain ⟨A',lo',hs',hm',hb',hsub,hcut,hfill⟩ :=
    fill_lags_below_cut A lo hi cut t hs hlo hhi ht hm ds hd
  refine ⟨A',lo',hs',hm',hb',hsub,hcut,?_⟩
  intro x a hp hpos hle
  by_cases he : a-x = t
  · exact he
  exfalso
  have hmem : a-x ∈ ds := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨(a-x).toNat,List.mem_range.mpr (by omega),
      Int.toNat_of_nonneg (by omega)⟩,?_⟩
    exact decide_eq_true_eq.mpr ⟨hpos,he⟩
  obtain ⟨u,v,hu,hv,hgap⟩ := hfill _ hmem
  exact hp.2 ⟨hp.1.1,u,v,hu,hv,by omega⟩

#print axioms HoleTailTransport.parent_localization
#print axioms HoleTailTransport.protected_antitone_same_terminal
#print axioms HoleTailTransport.remote_pair_sidon
#print axioms HoleTailTransport.remote_pair_preserves_missing
#print axioms HoleTailTransport.fill_lags_below_cut
#print axioms HoleTailTransport.suppress_short_protection


/-- A fixed positive missing translation has at most one surviving
short positive protected charge after the remote extension. -/
theorem surviving_protected_pair_unique {A : Int → Prop} {t W : Int}
    (hs : IsSidonSum A) (_ht : 0 < t)
    (hsuppress : ∀ x a, ProtectedAt A x a → 0 < a-x → a-x ≤ W → a-x = t)
    {a b c e : Int} (hb : A b) (he : A e)
    (ha : ProtectedAt A (b+t) a) (hc : ProtectedAt A (e+t) c)
    (hpos : 0 < a-(b+t)) (hpos' : 0 < c-(e+t))
    (hle : a-(b+t) ≤ W) (hle' : c-(e+t) ≤ W) :
    a = c ∧ b = e := by
  have h1 := hsuppress (b+t) a ha hpos hle
  have h2 := hsuppress (e+t) c hc hpos' hle'
  exact difference_owner_nonzero hs ha.1.1 hb hc.1.1 he (by omega) (by omega)

/-- If the terminal set has no pair of gap 2t, even the sole surviving
lag t cannot contribute in the right-edge window. This constructs an
exact zero-supply extension without preserving diameter or density. -/
theorem endpoint_zero_supply_extension (A : Int → Prop) (lo M t : Int) (W : Nat)
    (hs : IsSidonSum A) (hlo : ∀ z, A z → lo ≤ z)
    (hmax : ∀ z, A z → z ≤ M) (ht : 0 < t) (_htW : t ≤ (W : Int))
    (hm : MissingShift A t)
    (hno2 : MissingShift (terminalPred A M (W : Int)) (2*t)) :
    ∃ A' : Int → Prop, ∃ lo' : Int,
      IsSidonSum A' ∧ MissingShift A' t ∧
      (∀ z, A' z → lo' ≤ z ∧ z ≤ M) ∧
      (∀ z, A z → A' z) ∧
      (∀ z, M-2*(W : Int) ≤ z → (A' z ↔ A z)) ∧
      (∀ a b, A' b → M-(W : Int) ≤ b+t → 0 < a-(b+t) →
        ¬ ProtectedAt A' (b+t) a) := by
  obtain ⟨A',lo',hs',hm',hbound,hsub,hcut,hsuppress⟩ :=
    suppress_short_protection A lo M (M-2*(W : Int)) t W hs hlo hmax ht hm
  refine ⟨A',lo',hs',hm',hbound,hsub,hcut,?_⟩
  intro a b hb hedge hpos hp
  have haa : A' a := hp.1.1
  have haM := (hbound a haa).2
  have hlag := hsuppress (b+t) a hp hpos (by omega)
  have haE : M-2*(W : Int) ≤ a := by omega
  have hbE : M-2*(W : Int) ≤ b := by omega
  exact hno2 a b ⟨(hcut a haE).mp haa,haE⟩
    ⟨(hcut b hbE).mp hb,hbE⟩ (by omega)

#print axioms HoleTailTransport.surviving_protected_pair_unique
#print axioms HoleTailTransport.endpoint_zero_supply_extension


/-- A genuine small Sidon control, not a hypothetical profile. -/
theorem complement_control_sidon :
    IsSidonSum (fun z : Int => z ∈ ([0,1,7,9] : List Int)) := by
  apply (sidon_iff_positive_owners _).mpr
  intro a b c e ha hb hc he hpos hdiff
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb hc he
  omega

/-- The new capacity strictly cuts the actual located candidate count. -/
theorem complement_control_strict :
    (transitionLags [0,1,7,9] [0,1] 3 6).length = 3 ∧
    (complementSlots [0,1,7,9] 3 12).length = 3 ∧
    (possibleDiagonal [0,1,7,9] 3).length = 0 ∧
    ShiftValid (fun z : Int => z ∈ ([0,1,7,9] : List Int)) 3 ⟨7,0,1,9⟩ := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

#print axioms HoleTailTransport.protected_localization
#print axioms HoleTailTransport.diagonalChildren_nodup
#print axioms HoleTailTransport.row_count_diagonal_identity
#print axioms HoleTailTransport.sidon_iff_positive_owners
#print axioms HoleTailTransport.complement_control_sidon
#print axioms HoleTailTransport.complement_control_strict


/-! ## Reserved endpoint differences impose a middle-owner packing cost -/

structure SuppressionEdge where
  upper : Int
  lower : Int

def edgeLag (p : SuppressionEdge) : Int := p.upper-p.lower

def InternalOwner (A E : Int → Prop) (p : SuppressionEdge) : Prop :=
  A p.upper ∧ A p.lower ∧ ¬ E p.upper ∧ ¬ E p.lower ∧ 0 < edgeLag p

def Reserved (E : Int → Prop) (d : Int) : Prop :=
  ∃ u v, E u ∧ E v ∧ u-v=d ∧ d ≠ 0

/-- Signed difference and sum mask. Both signs of the first difference
are equivalent since the reserved spectrum is symmetric. -/
def MaskConflict (E : Int → Prop) (p q : SuppressionEdge) : Prop :=
  Reserved E (edgeLag p-edgeLag q) ∧ Reserved E (edgeLag p+edgeLag q)

theorem reserved_disjoint_owner {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) {u v : Int} (hu : A u) (hv : A v)
    (h : Reserved E (u-v)) : E u ∧ E v := by
  obtain ⟨x,y,hx,hy,he,hn⟩ := h
  obtain ⟨h1,h2⟩ := difference_owner_nonzero hs hu hv (hE x hx) (hE y hy) hn he.symm
  exact ⟨h1.symm ▸ hx,h2.symm ▸ hy⟩

/-- Two internally suppressed targets with a reserved difference AND
reserved sum cannot share any mark, in any orientation. -/
theorem mask_forces_disjoint {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) {p q : SuppressionEdge}
    (hp : InternalOwner A E p) (hq : InternalOwner A E q)
    (hm : MaskConflict E p q) :
    p.upper ≠ q.upper ∧ p.upper ≠ q.lower ∧
      p.lower ≠ q.upper ∧ p.lower ≠ q.lower := by
  obtain ⟨hpu,hpl,hpun,hpln,hpg⟩ := hp
  obtain ⟨hqu,hql,hqun,hqln,hqg⟩ := hq
  obtain ⟨hminus,hplus⟩ := hm
  have hrev : Reserved E (edgeLag q-edgeLag p) := by
    obtain ⟨u,v,hu,hv,h,hn⟩ := hminus
    exact ⟨v,u,hv,hu,by omega,by omega⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro h
    have h' : Reserved E (q.lower-p.lower) := by
      have he : q.lower-p.lower = edgeLag p-edgeLag q := by unfold edgeLag; omega
      rw [he]
      exact hminus
    exact hqln (reserved_disjoint_owner hs hE hql hpl h').1
  · intro h
    have h' : Reserved E (q.upper-p.lower) := by
      have he : q.upper-p.lower = edgeLag p+edgeLag q := by unfold edgeLag; omega
      rw [he]
      exact hplus
    exact hqun (reserved_disjoint_owner hs hE hqu hpl h').1
  · intro h
    have h' : Reserved E (p.upper-q.lower) := by
      have he : p.upper-q.lower = edgeLag p+edgeLag q := by unfold edgeLag; omega
      rw [he]
      exact hplus
    exact hpun (reserved_disjoint_owner hs hE hpu hql h').1
  · intro h
    have h' : Reserved E (p.upper-q.upper) := by
      have he : p.upper-q.upper = edgeLag p-edgeLag q := by unfold edgeLag; omega
      rw [he]
      exact hminus
    exact hpun (reserved_disjoint_owner hs hE hpu hqu h').1

def edgeMarks (p : SuppressionEdge) : List Int := [p.upper,p.lower]

def allEdgeMarks (ps : List SuppressionEdge) : List Int := ps.flatMap edgeMarks

theorem edgeMarks_nodup {A E : Int → Prop} {p : SuppressionEdge}
    (hp : InternalOwner A E p) : (edgeMarks p).Nodup := by
  have h := hp.2.2.2.2
  unfold edgeLag at h
  simp [edgeMarks]
  omega

theorem allEdgeMarks_nodup {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) (ps : List SuppressionEdge)
    (hv : ∀ p ∈ ps, InternalOwner A E p)
    (hm : ps.Pairwise (MaskConflict E)) : (allEdgeMarks ps).Nodup := by
  induction ps with
  | nil => simp [allEdgeMarks]
  | cons p ps ih =>
    have hp := hv p (by simp)
    have ht := List.pairwise_cons.mp hm
    have hv' : ∀ q ∈ ps, InternalOwner A E q := fun q h => hv q (by simp [h])
    change (edgeMarks p ++ allEdgeMarks ps).Nodup
    refine List.nodup_append.mpr ⟨edgeMarks_nodup hp,ih hv' ht.2,?_⟩
    intro a ha b hb he
    obtain ⟨q,hq,hb'⟩ := List.mem_flatMap.mp hb
    have hd := mask_forces_disjoint hs hE hp (hv' q hq) (ht.1 q hq)
    simp [edgeMarks] at ha hb'
    rcases ha with ha | ha <;> rcases hb' with hb' | hb' <;> omega

theorem allEdgeMarks_length (ps : List SuppressionEdge) :
    (allEdgeMarks ps).length = 2*ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (edgeMarks p ++ allEdgeMarks ps).length = 2*(ps.length+1)
    rw [List.length_append,ih]
    simp [edgeMarks]
    omega

theorem unit_mass_length (xs : List Int) : mass (fun _ => 1) xs = (xs.length : Int) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [mass_cons,ih]
    simp
    omega

/-- A masked family of internally suppressed lags consumes two distinct
actual middle marks per lag, not merely one lag slot. -/
theorem internal_suppression_capacity {As Es Ms : List Int}
    (hs : IsSidonSum (fun a => a ∈ As))
    (hE : ∀ a ∈ Es, a ∈ As) (hM : Ms.Nodup)
    (hcover : ∀ a ∈ As, a ∉ Es → a ∈ Ms)
    (ps : List SuppressionEdge)
    (hv : ∀ p ∈ ps, InternalOwner (fun a => a ∈ As) (fun a => a ∈ Es) p)
    (hm : ps.Pairwise (MaskConflict (fun a => a ∈ Es))) :
    2*ps.length ≤ Ms.length := by
  have hn := allEdgeMarks_nodup hs hE ps hv hm
  have hsub : ∀ a ∈ allEdgeMarks ps, a ∈ Ms := by
    intro a ha
    obtain ⟨p,hp,ha'⟩ := List.mem_flatMap.mp ha
    have hp' := hv p hp
    simp [edgeMarks] at ha'
    rcases ha' with h | h
    · subst a
      exact hcover _ hp'.1 hp'.2.2.1
    · subst a
      exact hcover _ hp'.2.1 hp'.2.2.2.1
  have h := mass_subset_le (fun _ => 1) hn hM hsub (fun _ => by decide)
  rw [unit_mass_length,unit_mass_length,allEdgeMarks_length] at h
  omega

#print axioms HoleTailTransport.reserved_disjoint_owner
#print axioms HoleTailTransport.mask_forces_disjoint
#print axioms HoleTailTransport.allEdgeMarks_nodup
#print axioms HoleTailTransport.internal_suppression_capacity


/-! ## Rank penalty for simultaneous disjoint suppression -/

def triangular : Nat → Int
  | 0 => 0
  | n+1 => triangular n + (n : Int)

theorem triangular_double (n : Nat) :
    2*triangular n = (n : Int)*((n : Int)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 2*(triangular n + (n : Int)) = ((n : Int)+1)*(((n : Int)+1)-1)
    have hi : 2*triangular n = (n : Int)*(n : Int)-(n : Int) := by
      simpa [Int.mul_sub] using ih
    rw [show (n : Int)+1-1 = (n : Int) by omega, Int.add_mul, Int.one_mul]
    omega

theorem sorted_rank_lower (xs : List Int) (m : Int)
    (hs : xs.Pairwise (fun a b => a<b)) (hm : ∀ a ∈ xs, m ≤ a) :
    (xs.length : Int)*m + triangular xs.length ≤ mass id xs := by
  induction xs generalizing m with
  | nil => simp [mass,triangular]
  | cons a xs ih =>
    have ht := List.pairwise_cons.mp hs
    have ha := hm a (by simp)
    have htail : ∀ b ∈ xs, m+1 ≤ b := by
      intro b hb
      have h := ht.1 b hb
      omega
    have hh := ih (m+1) ht.2 htail
    change ((xs.length+1 : Nat) : Int)*m + triangular (xs.length+1) ≤ mass id (a::xs)
    rw [mass_cons]
    simp only [triangular, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, id_eq] at *
    omega

theorem rank_lower (xs : List Int) (m : Int) (hn : xs.Nodup)
    (hm : ∀ a ∈ xs, m ≤ a) :
    (xs.length : Int)*m + triangular xs.length ≤ mass id xs := by
  let le : Int → Int → Bool := fun a b => decide (a ≤ b)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hle : ys.Pairwise (fun a b => a ≤ b) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by
        change decide (a≤c) = true
        have h1' : a≤b := of_decide_eq_true h1
        have h2' : b≤c := of_decide_eq_true h2
        exact decide_eq_true_eq.mpr (by omega))
      (fun a b => by
        by_cases h : a≤b
        · simp [le,h]
        · have hb : b≤a := by omega
          simp [le,h,hb])
      xs
    exact h.imp (fun h => of_decide_eq_true h)
  have hnd : ys.Nodup := hp.nodup_iff.mpr hn
  have hlt : ys.Pairwise (fun a b => a<b) := by
    change ys.Pairwise (fun a b => a ≠ b) at hnd
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have h2 := hnd i j hi hj hij
    omega
  have h := sorted_rank_lower ys m hlt (fun a ha => hm a (hp.mem_iff.mp ha))
  rw [hp.length_eq, mass_perm id hp] at h
  exact h

theorem mass_negate (xs : List Int) :
    mass id (xs.map (fun a => -a)) = -(mass id xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    rw [List.map_cons,mass_cons,mass_cons,ih]
    simp only [id_eq]
    omega

theorem rank_upper (xs : List Int) (M : Int) (hn : xs.Nodup)
    (hM : ∀ a ∈ xs, a ≤ M) :
    mass id xs + triangular xs.length ≤ (xs.length : Int)*M := by
  have hn' : (xs.map (fun a : Int => -a)).Nodup :=
    List.Pairwise.map _ (fun a b h he => h (by omega)) hn
  have hm : ∀ a ∈ xs.map (fun a : Int => -a), -M ≤ a := by
    intro a ha
    obtain ⟨b,hb,he⟩ := List.mem_map.mp ha
    have h := hM b hb
    omega
  have h := rank_lower _ (-M) hn' hm
  rw [List.length_map,mass_negate] at h
  rw [Int.mul_neg] at h
  omega

theorem edgeLag_sum_identity (ps : List SuppressionEdge) :
    (ps.map edgeLag).sum =
      mass id (ps.map SuppressionEdge.upper) - mass id (ps.map SuppressionEdge.lower) := by
  induction ps with
  | nil => decide
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,mass_cons,edgeLag,id_eq]
    have h := ih
    omega

theorem masked_span_cost {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) (lo hi : Int)
    (hb : ∀ a, A a → ¬ E a → lo ≤ a ∧ a ≤ hi)
    (ps : List SuppressionEdge)
    (hv : ∀ p ∈ ps, InternalOwner A E p)
    (hm : ps.Pairwise (MaskConflict E)) :
    (ps.map edgeLag).sum + 2*triangular ps.length ≤
      (ps.length : Int)*(hi-lo) := by
  have hu : (ps.map SuppressionEdge.upper).Nodup := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem] at hm ⊢
    intro i j hi' hj hij
    have h := hm i j hi' hj hij
    exact (mask_forces_disjoint hs hE
      (hv _ (List.getElem_mem hi')) (hv _ (List.getElem_mem hj)) h).1
  have hl : (ps.map SuppressionEdge.lower).Nodup := by
    apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem] at hm ⊢
    intro i j hi' hj hij
    have h := hm i j hi' hj hij
    exact (mask_forces_disjoint hs hE
      (hv _ (List.getElem_mem hi')) (hv _ (List.getElem_mem hj)) h).2.2.2
  have hU : ∀ a ∈ ps.map SuppressionEdge.upper, a ≤ hi := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ (hb _ (hv p hp).1 (hv p hp).2.2.1).2
  have hL : ∀ a ∈ ps.map SuppressionEdge.lower, lo ≤ a := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ (hb _ (hv p hp).2.1 (hv p hp).2.2.2.1).1
  have h1 := rank_upper _ hi hu hU
  have h2 := rank_lower _ lo hl hL
  rw [List.length_map] at h1 h2
  have hsum := edgeLag_sum_identity ps
  rw [Int.mul_sub]
  omega

#print axioms HoleTailTransport.triangular_double
#print axioms HoleTailTransport.sorted_rank_lower
#print axioms HoleTailTransport.rank_lower
#print axioms HoleTailTransport.rank_upper
#print axioms HoleTailTransport.masked_span_cost


/-! ## One-mask chains: cancellation of shared middle vertices -/

def DifferenceMask (E : Int → Prop) (p q : SuppressionEdge) : Prop :=
  Reserved E (edgeLag p-edgeLag q)

theorem difference_mask_distinct {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) {p q : SuppressionEdge}
    (hp : InternalOwner A E p) (hq : InternalOwner A E q)
    (hm : DifferenceMask E p q) :
    p.upper ≠ q.upper ∧ p.lower ≠ q.lower := by
  obtain ⟨hpu,hpl,hpun,hpln,_⟩ := hp
  obtain ⟨hqu,hql,hqun,hqln,_⟩ := hq
  refine ⟨?_,?_⟩
  · intro he
    have h' : Reserved E (q.lower-p.lower) := by
      have h : q.lower-p.lower = edgeLag p-edgeLag q := by unfold edgeLag; omega
      rw [h]
      exact hm
    exact hqln (reserved_disjoint_owner hs hE hql hpl h').1
  · intro he
    have h' : Reserved E (p.upper-q.upper) := by
      have h : p.upper-q.upper = edgeLag p-edgeLag q := by unfold edgeLag; omega
      rw [h]
      exact hm
    exact hpun (reserved_disjoint_owner hs hE hpu hqu h').1

theorem difference_mask_maps_nodup {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) (ps : List SuppressionEdge)
    (hv : ∀ p ∈ ps, InternalOwner A E p)
    (hm : ps.Pairwise (DifferenceMask E)) :
    (ps.map SuppressionEdge.upper).Nodup ∧ (ps.map SuppressionEdge.lower).Nodup := by
  constructor
  · apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem] at hm ⊢
    intro i j hi hj hij
    exact (difference_mask_distinct hs hE (hv _ (List.getElem_mem hi))
      (hv _ (List.getElem_mem hj)) (hm i j hi hj hij)).1
  · apply List.pairwise_map.mpr
    rw [List.pairwise_iff_getElem] at hm ⊢
    intro i j hi hj hij
    exact (difference_mask_distinct hs hE (hv _ (List.getElem_mem hi))
      (hv _ (List.getElem_mem hj)) (hm i j hi hj hij)).2

def upperEnds (ps : List SuppressionEdge) : List Int :=
  minus (ps.map SuppressionEdge.upper) (ps.map SuppressionEdge.lower)

def lowerEnds (ps : List SuppressionEdge) : List Int :=
  minus (ps.map SuppressionEdge.lower) (ps.map SuppressionEdge.upper)

theorem minus_mem {a : Int} {xs ys : List Int} :
    a ∈ minus xs ys ↔ a ∈ xs ∧ a ∉ ys := by
  simp [minus]

theorem ends_cancel (ps : List SuppressionEdge)
    (hu : (ps.map SuppressionEdge.upper).Nodup)
    (hl : (ps.map SuppressionEdge.lower).Nodup) :
    (upperEnds ps).length = (lowerEnds ps).length ∧
      (ps.map edgeLag).sum = mass id (upperEnds ps) - mass id (lowerEnds ps) := by
  let U := ps.map SuppressionEdge.upper
  let V := ps.map SuppressionEdge.lower
  have h1 := mass_split (fun _ => 1) U V
  have h2 := mass_split (fun _ => 1) V U
  have h3 := common_mass (fun _ => 1) hu hl
  have h4 := mass_split id U V
  have h5 := mass_split id V U
  have h6 := common_mass id hu hl
  have h7 := edgeLag_sum_identity ps
  change (ps.map edgeLag).sum = mass id U - mass id V at h7
  simp only [unit_mass_length, U, V, List.length_map] at h1 h2 h3
  constructor
  · unfold upperEnds lowerEnds
    omega
  · change (ps.map edgeLag).sum = mass id (minus U V) - mass id (minus V U)
    dsimp [U,V] at h4 h5 h6 h7 ⊢
    omega

/-- Reserving only differences allows chains. Shared middle vertices
cancel from the total occupied-lag weight. The two surviving endpoint
lists have the same length c. At least r+c middle marks are needed. -/
theorem chain_mark_capacity {As Es Ms : List Int}
    (hs : IsSidonSum (fun a => a ∈ As))
    (hE : ∀ a ∈ Es, a ∈ As) (hM : Ms.Nodup)
    (hcover : ∀ a ∈ As, a ∉ Es → a ∈ Ms)
    (ps : List SuppressionEdge)
    (hv : ∀ p ∈ ps, InternalOwner (fun a => a ∈ As) (fun a => a ∈ Es) p)
    (hm : ps.Pairwise (DifferenceMask (fun a => a ∈ Es))) :
    ps.length + (upperEnds ps).length ≤ Ms.length := by
  obtain ⟨hu,hl⟩ := difference_mask_maps_nodup hs hE ps hv hm
  have hne : (upperEnds ps).Nodup := List.filter_sublist.nodup hu
  have hnd : (ps.map SuppressionEdge.lower ++ upperEnds ps).Nodup := by
    refine List.nodup_append.mpr ⟨hl,hne,?_⟩
    intro a ha b hb he
    have hh := (minus_mem.mp hb).2
    exact hh (he ▸ ha)
  have hsub : ∀ a ∈ ps.map SuppressionEdge.lower ++ upperEnds ps, a ∈ Ms := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
      subst a
      exact hcover _ (hv p hp).2.1 (hv p hp).2.2.2.1
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp (minus_mem.mp ha).1
      subst a
      exact hcover _ (hv p hp).1 (hv p hp).2.2.1
  have h := mass_subset_le (fun _ => 1) hnd hM hsub (fun _ => by decide)
  simp only [unit_mass_length,List.length_append,List.length_map] at h
  omega

/-- Full weighted span budget after cancellation. Unlike the old mask,
no sum of two targets is required to be reserved. -/
theorem chain_span_cost {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) (lo hi : Int)
    (hb : ∀ a, A a → ¬ E a → lo ≤ a ∧ a ≤ hi)
    (ps : List SuppressionEdge) (hv : ∀ p ∈ ps, InternalOwner A E p)
    (hm : ps.Pairwise (DifferenceMask E)) :
    (ps.map edgeLag).sum + 2*triangular (upperEnds ps).length ≤
      ((upperEnds ps).length : Int)*(hi-lo) := by
  obtain ⟨hu,hl⟩ := difference_mask_maps_nodup hs hE ps hv hm
  obtain ⟨hlen,hcancel⟩ := ends_cancel ps hu hl
  have hnU : (upperEnds ps).Nodup := List.filter_sublist.nodup hu
  have hnL : (lowerEnds ps).Nodup := List.filter_sublist.nodup hl
  have hU : ∀ a ∈ upperEnds ps, a ≤ hi := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (minus_mem.mp ha).1
    exact he ▸ (hb _ (hv p hp).1 (hv p hp).2.2.1).2
  have hL : ∀ a ∈ lowerEnds ps, lo ≤ a := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp (minus_mem.mp ha).1
    exact he ▸ (hb _ (hv p hp).2.1 (hv p hp).2.2.2.1).1
  have h1 := rank_upper _ hi hnU hU
  have h2 := rank_lower _ lo hnL hL
  rw [← hlen] at h2
  rw [Int.mul_sub]
  omega

/-- Explicit form of the old rank penalty, now with the weaker mask. -/
theorem difference_only_span_cost {A E : Int → Prop} (hs : IsSidonSum A)
    (hE : ∀ a, E a → A a) (lo hi : Int)
    (hb : ∀ a, A a → ¬ E a → lo ≤ a ∧ a ≤ hi)
    (ps : List SuppressionEdge) (hv : ∀ p ∈ ps, InternalOwner A E p)
    (hm : ps.Pairwise (DifferenceMask E)) :
    (ps.map edgeLag).sum + 2*triangular ps.length ≤
      (ps.length : Int)*(hi-lo) := by
  obtain ⟨hu,hl⟩ := difference_mask_maps_nodup hs hE ps hv hm
  have hU : ∀ a ∈ ps.map SuppressionEdge.upper, a ≤ hi := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ (hb _ (hv p hp).1 (hv p hp).2.2.1).2
  have hL : ∀ a ∈ ps.map SuppressionEdge.lower, lo ≤ a := by
    intro a ha
    obtain ⟨p,hp,he⟩ := List.mem_map.mp ha
    exact he ▸ (hb _ (hv p hp).2.1 (hv p hp).2.2.2.1).1
  have h1 := rank_upper _ hi hu hU
  have h2 := rank_lower _ lo hl hL
  rw [List.length_map] at h1 h2
  have hsum := edgeLag_sum_identity ps
  rw [Int.mul_sub]
  omega

#print axioms HoleTailTransport.difference_mask_distinct
#print axioms HoleTailTransport.difference_mask_maps_nodup
#print axioms HoleTailTransport.ends_cancel
#print axioms HoleTailTransport.chain_mark_capacity
#print axioms HoleTailTransport.chain_span_cost
#print axioms HoleTailTransport.difference_only_span_cost


/-! ## Quantitative weighted rank stability (integer Lipschitz tests) -/

def rankMass (f : Int → Int) (m : Int) : Nat → Int
  | 0 => 0
  | n+1 => f m + rankMass f (m+1) n

theorem rankMass_id (m : Int) (n : Nat) :
    rankMass id m n = (n : Int)*m + triangular n := by
  induction n generalizing m with
  | zero => simp [rankMass,triangular]
  | succ n ih =>
    change m + rankMass id (m+1) n = ((n+1 : Nat) : Int)*m + triangular (n+1)
    rw [ih]
    simp only [triangular,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.add_mul,Int.mul_one,Int.one_mul]
    omega

theorem rankMass_add (f : Int → Int) (m : Int) (a b : Nat) :
    rankMass f m (a+b) = rankMass f m a + rankMass f (m+(a : Int)) b := by
  induction a generalizing m with
  | zero => simp [rankMass]
  | succ a ih =>
    rw [show a+1+b = (a+b)+1 by omega]
    simp only [rankMass,ih]
    have h : m+1+(a : Int) = m+((a+1 : Nat) : Int) := by omega
    rw [h]
    omega

def BoundedLip (f : Int → Int) (L : Int) : Prop :=
  ∀ a b, a ≤ b → f b-f a ≤ L*(b-a) ∧ f a-f b ≤ L*(b-a)

theorem sorted_rank_test (xs : List Int) (m L : Int) (f : Int → Int)
    (hs : xs.Pairwise (fun a b => a<b)) (hm : ∀ a ∈ xs, m ≤ a)
    (hf : BoundedLip f L) :
    mass f xs-rankMass f m xs.length ≤
      L*(mass id xs-rankMass id m xs.length) ∧
    rankMass f m xs.length-mass f xs ≤
      L*(mass id xs-rankMass id m xs.length) := by
  induction xs generalizing m with
  | nil => simp [mass,rankMass]
  | cons a xs ih =>
    have ht := List.pairwise_cons.mp hs
    have ha := hm a (by simp)
    have htail : ∀ b ∈ xs, m+1 ≤ b := by
      intro b hb
      have h := ht.1 b hb
      omega
    have h1 := ih (m+1) ht.2 htail
    have h2 := hf m a ha
    simp only [List.length_cons,rankMass,mass_cons,id_eq,Int.mul_sub,Int.mul_add] at *
    omega

theorem rank_test (xs : List Int) (m L : Int) (f : Int → Int)
    (hn : xs.Nodup) (hm : ∀ a ∈ xs, m ≤ a)
    (hf : BoundedLip f L) :
    mass f xs-rankMass f m xs.length ≤
      L*(mass id xs-rankMass id m xs.length) ∧
    rankMass f m xs.length-mass f xs ≤
      L*(mass id xs-rankMass id m xs.length) := by
  let le : Int → Int → Bool := fun a b => decide (a≤b)
  let ys := xs.mergeSort le
  have hp : ys.Perm xs := List.mergeSort_perm xs le
  have hle : ys.Pairwise (fun a b => a≤b) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c h1 h2 => by
        change decide (a≤c) = true
        have h1' : a≤b := of_decide_eq_true h1
        have h2' : b≤c := of_decide_eq_true h2
        exact decide_eq_true_eq.mpr (by omega))
      (fun a b => by
        by_cases h : a≤b
        · simp [le,h]
        · have hb : b≤a := by omega
          simp [le,h,hb]) xs
    exact h.imp (fun h => of_decide_eq_true h)
  have hnd : ys.Nodup := hp.nodup_iff.mpr hn
  have hlt : ys.Pairwise (fun a b => a<b) := by
    change ys.Pairwise (fun a b => a≠b) at hnd
    rw [List.pairwise_iff_getElem] at hle hnd ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have h2 := hnd i j hi hj hij
    omega
  have h := sorted_rank_test ys m L f hlt (fun a ha => hm a (hp.mem_iff.mp ha)) hf
  rw [hp.length_eq,mass_perm f hp,mass_perm id hp] at h
  exact h

theorem mass_filter_split (f : Int → Int) (xs : List Int) (p : Int → Bool) :
    mass f xs = mass f (xs.filter p) + mass f (xs.filter (fun a => !p a)) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    cases h : p a <;> simp [h,mass_cons] <;> omega

theorem mass_bounds_on (f : Int → Int) (xs : List Int) (H : Int)
    (hf : ∀ a ∈ xs, 0 ≤ f a ∧ f a ≤ H) :
    0 ≤ mass f xs ∧ mass f xs ≤ (xs.length : Int)*H := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have h1 := hf a (by simp)
    have h2 := ih (fun b hb => hf b (by simp [hb]))
    simp only [mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

theorem rankMass_bounds (f : Int → Int) (m H : Int) (n : Nat)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ H) :
    0 ≤ rankMass f m n ∧ rankMass f m n ≤ (n : Int)*H := by
  induction n generalizing m with
  | zero => simp [rankMass]
  | succ n ih =>
    have h1 := hf m
    have h2 := ih (m+1)
    change 0 ≤ f m + rankMass f (m+1) n ∧
      f m + rankMass f (m+1) n ≤ ((n+1 : Nat) : Int)*H
    simp only [Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    omega

def goodRanks (xs : List Int) (m : Int) : List Int :=
  xs.filter (fun a => decide (m≤a))

def badRanks (xs : List Int) (m : Int) : List Int :=
  xs.filter (fun a => !decide (m≤a))

/-- Full finite rank-transfer with exceptional low values, no limiting
or profile assumption. The error uses the actual rank slack and bad count. -/
theorem rank_test_with_exceptions (xs : List Int) (m L H : Int) (f : Int → Int)
    (hn : xs.Nodup) (h0 : ∀ a ∈ xs, 0 ≤ a) (hL : 0 ≤ L)
    (hf : BoundedLip f L) (hH : ∀ a, 0 ≤ f a ∧ f a ≤ H) :
    let g := (goodRanks xs m).length
    let b := (badRanks xs m).length
    let err := L*(mass id xs-rankMass id m g)+(b : Int)*H
    mass f xs-rankMass f m xs.length ≤ err ∧
    rankMass f m xs.length-mass f xs ≤ err := by
  dsimp only
  let G := goodRanks xs m
  let B := badRanks xs m
  have hsplit (w : Int → Int) : mass w xs = mass w G + mass w B :=
    mass_filter_split w xs _
  have hlen0 := hsplit (fun _ => 1)
  simp only [unit_mass_length] at hlen0
  have hlen : xs.length = G.length+B.length := by omega
  have hGn : G.Nodup := List.filter_sublist.nodup hn
  have hGm : ∀ a ∈ G, m≤a := by
    intro a ha
    exact of_decide_eq_true (List.mem_filter.mp ha).2
  have hB0 : ∀ a ∈ B, 0≤a := fun a ha => h0 a (List.mem_filter.mp ha).1
  have h1 := rank_test G m L f hGn hGm hf
  have h2 := mass_bounds_on f B H (fun a _ => hH a)
  have h3 := rankMass_bounds f (m+(G.length : Int)) H B.length hH
  have hnonneg (bs : List Int) (hb : ∀ a ∈ bs, 0≤a) : 0 ≤ mass id bs := by
    induction bs with
    | nil => simp [mass]
    | cons a bs ih =>
      have ha := hb a (by simp)
      have ht := ih (fun b h => hb b (by simp [h]))
      rw [mass_cons]
      change 0 ≤ a+mass id bs
      omega
  have h4 := hnonneg B hB0
  have h5 := hsplit id
  have h6 := hsplit f
  have h7 := rankMass_add f m G.length B.length
  rw [← hlen] at h7
  have h8 := Int.mul_le_mul_of_nonneg_left
    (show mass id G-rankMass id m G.length ≤ mass id xs-rankMass id m G.length by omega) hL
  change mass f xs-rankMass f m xs.length ≤
      L*(mass id xs-rankMass id m G.length)+(B.length : Int)*H ∧
    rankMass f m xs.length-mass f xs ≤
      L*(mass id xs-rankMass id m G.length)+(B.length : Int)*H
  omega

#print axioms HoleTailTransport.rankMass_id
#print axioms HoleTailTransport.rankMass_add
#print axioms HoleTailTransport.sorted_rank_test
#print axioms HoleTailTransport.rank_test
#print axioms HoleTailTransport.rank_test_with_exceptions


/-- Exact triangular cross term. -/
theorem triangular_add (a b : Nat) :
    triangular (a+b) = triangular a + triangular b + (a : Int)*(b : Int) := by
  induction b with
  | zero => simp [triangular]
  | succ b ih =>
    change triangular (a+b) + ((a+b : Nat) : Int) =
      triangular a + (triangular b+(b : Int)) + (a : Int)*((b+1 : Nat) : Int)
    rw [ih]
    simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

/-- The upper rank slack pays for each low outlier, with an additional
quadratic penalty in the number of exceptions. Works for all distinct
nonnegative integer lists, including the actual clockwise gaps. -/
theorem rank_outlier_penalty (xs : List Int) (G m : Int)
    (hn : xs.Nodup) (h0 : ∀ a ∈ xs, 0 ≤ a)
    (hG : ∀ a ∈ xs, a ≤ G) :
    let b := (badRanks xs m).length
    (b : Int)*(G-m+1-(xs.length : Int)) + triangular b + (b : Int) ≤
      (xs.length : Int)*G-triangular xs.length-mass id xs := by
  dsimp only
  let U := goodRanks xs m
  let B := badRanks xs m
  have hsplit (w : Int → Int) : mass w xs = mass w U + mass w B :=
    mass_filter_split w xs _
  have hlen0 := hsplit (fun _ => 1)
  simp only [unit_mass_length] at hlen0
  have hlen : xs.length = U.length+B.length := by omega
  have hnU : U.Nodup := List.filter_sublist.nodup hn
  have h1 := rank_upper U G hnU (fun a ha => hG a (List.mem_filter.mp ha).1)
  have h2 := mass_bounds_on id B (m-1) (by
    intro a ha
    have hmem := List.mem_filter.mp ha
    have hlt : ¬ m≤a := by
      simpa only [Bool.not_eq_true',decide_eq_false_iff_not] using hmem.2
    exact ⟨h0 a hmem.1,by change a≤m-1; omega⟩)
  have h3 := hsplit id
  have h4 := triangular_add U.length B.length
  have h5 := triangular_double B.length
  change ((B.length : Nat) : Int)*(G-m+1-(xs.length : Int)) +
    triangular B.length + (B.length : Int) ≤
    (xs.length : Int)*G-triangular xs.length-mass id xs
  rw [hlen,h4]
  simp only [Int.natCast_add,Int.mul_add,Int.add_mul,Int.mul_sub,Int.mul_one] at *
  have hcomm : (B.length : Int)*(U.length : Int) =
      (U.length : Int)*(B.length : Int) := Int.mul_comm _ _
  omega

/-- Isolating a band by subtracting two prefix estimates costs the sum
of the two explicit errors. This is an exact integer test identity. -/
theorem isolate_band (f : Int → Int) (xs ys : List Int) (m : Int)
    (e1 e2 : Int)
    (h1 : mass f xs-rankMass f m xs.length ≤ e1)
    (h2 : rankMass f m xs.length-mass f xs ≤ e1)
    (h3 : mass f (xs++ys)-rankMass f m (xs++ys).length ≤ e2)
    (h4 : rankMass f m (xs++ys).length-mass f (xs++ys) ≤ e2) :
    mass f ys-rankMass f (m+(xs.length : Int)) ys.length ≤ e1+e2 ∧
    rankMass f (m+(xs.length : Int)) ys.length-mass f ys ≤ e1+e2 := by
  rw [mass_append,List.length_append,rankMass_add] at h3 h4
  omega

#print axioms HoleTailTransport.triangular_add
#print axioms HoleTailTransport.rank_outlier_penalty
#print axioms HoleTailTransport.isolate_band


/-! ## Polynomial obstruction to the cyclic uniform-band limit -/

def pow2 (a : Int) : Int := a*a
def pow3 (a : Int) : Int := a*a*a
def pow4 (a : Int) : Int := a*a*a*a

theorem sq_nonneg_core (a : Int) : 0 ≤ pow2 a := by
  unfold pow2
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have h2 := Int.mul_nonneg hn hn
    grind

def pairMoment (f : Int → Int) : List Int → Int
  | [] => 0
  | a::xs => mass (fun b => f (a-b)) xs + pairMoment f xs

theorem pair_sq_nonneg (xs : List Int) : 0 ≤ pairMoment pow2 xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    have h := mass_nonneg (fun b => pow2 (a-b)) xs (fun b => sq_nonneg_core _)
    change 0 ≤ mass (fun b => pow2 (a-b)) xs + pairMoment pow2 xs
    omega

theorem row_sq_identity (a : Int) (xs : List Int) :
    mass (fun b => pow2 (a-b)) xs =
      (xs.length : Int)*pow2 a-2*a*mass id xs+mass pow2 xs := by
  induction xs with
  | nil => simp [mass]
  | cons b xs ih =>
    simp only [mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,id_eq]
    unfold pow2 at *
    grind

theorem row_fourth_identity (a : Int) (xs : List Int) :
    mass (fun b => pow4 (a-b)) xs =
      (xs.length : Int)*pow4 a-4*pow3 a*mass id xs+
        6*pow2 a*mass pow2 xs-4*a*mass pow3 xs+mass pow4 xs := by
  induction xs with
  | nil => simp [mass]
  | cons b xs ih =>
    simp only [mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,id_eq]
    unfold pow2 pow3 pow4 at *
    grind

theorem pair_sq_identity (xs : List Int) :
    pairMoment pow2 xs = (xs.length : Int)*mass pow2 xs-pow2 (mass id xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [pairMoment,row_sq_identity,ih,mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,id_eq]
    unfold pow2
    grind

theorem pair_fourth_identity (xs : List Int) :
    pairMoment pow4 xs = (xs.length : Int)*mass pow4 xs -
      4*mass id xs*mass pow3 xs+3*pow2 (mass pow2 xs) := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [pairMoment,row_fourth_identity,ih,mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,id_eq]
    unfold pow2 pow3 pow4
    grind

theorem mass_sq_cauchy (xs : List Int) :
    pow2 (mass id xs) ≤ (xs.length : Int)*mass pow2 xs := by
  have h := pair_sq_nonneg xs
  rw [pair_sq_identity] at h
  omega

theorem mass_map_sq (xs : List Int) :
    mass id (xs.map pow2) = mass pow2 xs ∧
    mass pow2 (xs.map pow2) = mass pow4 xs := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    simp only [List.map_cons,mass_cons,id_eq]
    obtain ⟨h1,h2⟩ := ih
    unfold pow2 pow4 at *
    grind

theorem second_fourth_cauchy (xs : List Int) :
    pow2 (mass pow2 xs) ≤ (xs.length : Int)*mass pow4 xs := by
  have h := mass_sq_cauchy (xs.map pow2)
  obtain ⟨h1,h2⟩ := mass_map_sq xs
  rw [h1,h2,List.length_map] at h
  exact h

def center16 (s : Int) (a : Int) : Int := 16*a-s

theorem center16_sum (xs : List Int) (s : Int) :
    mass id (xs.map (center16 s)) = 16*mass id xs-(xs.length : Int)*s := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    simp only [List.map_cons,mass_cons,List.length_cons,Int.natCast_add,Int.natCast_one,id_eq,center16] at *
    grind

theorem row_scale16 (xs : List Int) (a s : Int) :
    mass (fun b => pow2 (center16 s a-b)) (xs.map (center16 s)) =
      256*mass (fun b => pow2 (a-b)) xs ∧
    mass (fun b => pow4 (center16 s a-b)) (xs.map (center16 s)) =
      65536*mass (fun b => pow4 (a-b)) xs := by
  induction xs with
  | nil => simp [mass]
  | cons b xs ih =>
    simp only [List.map_cons,mass_cons]
    obtain ⟨h1,h2⟩ := ih
    rw [h1,h2]
    unfold center16 pow2 pow4
    grind

theorem pair_scale16 (xs : List Int) (s : Int) :
    pairMoment pow2 (xs.map (center16 s)) = 256*pairMoment pow2 xs ∧
    pairMoment pow4 (xs.map (center16 s)) = 65536*pairMoment pow4 xs := by
  induction xs with
  | nil => simp [pairMoment]
  | cons a xs ih =>
    simp only [List.map_cons,pairMoment]
    obtain ⟨h1,h2⟩ := ih
    obtain ⟨h3,h4⟩ := row_scale16 xs a s
    rw [h1,h2,h3,h4]
    omega

/-- For any sixteen integer points, their pairwise fourth moment is
at least the square of their pairwise second moment divided by 64.
No gap or color distribution is assumed. -/
theorem sixteen_moment_obstruction (xs : List Int) (hn : xs.length = 16) :
    pow2 (pairMoment pow2 xs) ≤ 64*pairMoment pow4 xs := by
  let ys := xs.map (center16 (mass id xs))
  have hyn : ys.length = 16 := by simp [ys,hn]
  have hy0 : mass id ys = 0 := by
    unfold ys
    rw [center16_sum,hn]
    omega
  have h1 := pair_sq_identity ys
  have h2 := pair_fourth_identity ys
  have h3 := second_fourth_cauchy ys
  rw [hyn,hy0] at h1 h2
  rw [hyn] at h3
  simp only [pow2,Int.mul_zero,Int.zero_mul,Int.sub_zero] at h1 h2 h3
  have h4 : pairMoment pow2 ys*pairMoment pow2 ys ≤ 64*pairMoment pow4 ys := by
    rw [h1,h2]
    grind
  obtain ⟨ha,hb⟩ := pair_scale16 xs (mass id xs)
  change pairMoment pow2 ys = 256*pairMoment pow2 xs at ha
  change pairMoment pow4 ys = 65536*pairMoment pow4 xs at hb
  rw [ha,hb] at h4
  let p := pairMoment pow2 xs
  let q := pairMoment pow4 xs
  change (256*p)*(256*p) ≤ 64*(65536*q) at h4
  have hscale : (256*p)*(256*p) = 65536*(p*p) := by grind
  rw [hscale] at h4
  change p*p ≤ 64*q
  omega

#print axioms HoleTailTransport.pair_sq_identity
#print axioms HoleTailTransport.pair_fourth_identity
#print axioms HoleTailTransport.mass_sq_cauchy
#print axioms HoleTailTransport.second_fourth_cauchy
#print axioms HoleTailTransport.pair_scale16
#print axioms HoleTailTransport.sixteen_moment_obstruction


def totalSecond (ss : List (List Int)) : Int :=
  (ss.map (pairMoment pow2)).sum

def totalFourth (ss : List (List Int)) : Int :=
  (ss.map (pairMoment pow4)).sum

theorem ensemble_local_bound (ss : List (List Int))
    (h16 : ∀ xs ∈ ss, xs.length = 16) :
    mass pow2 (ss.map (pairMoment pow2)) ≤ 64*totalFourth ss := by
  induction ss with
  | nil => decide
  | cons a ss ih =>
    have ha := sixteen_moment_obstruction a (h16 a (by simp))
    have ht := ih (fun xs hx => h16 xs (by simp [hx]))
    change mass pow2 (pairMoment pow2 a :: ss.map (pairMoment pow2)) ≤
      64*(pairMoment pow4 a+totalFourth ss)
    rw [mass_cons]
    omega

/-- All finite ensembles of 16-point lists obey the same aggregate
second/fourth moment restriction (no independence assumption). -/
theorem ensemble_moment_obstruction (ss : List (List Int))
    (h16 : ∀ xs ∈ ss, xs.length = 16) :
    pow2 (totalSecond ss) ≤ 64*(ss.length : Int)*totalFourth ss := by
  have h1 := ensemble_local_bound ss h16
  have h2 := mass_sq_cauchy (ss.map (pairMoment pow2))
  rw [List.length_map] at h2
  have hm : mass id (ss.map (pairMoment pow2)) = totalSecond ss := by
    simp [mass,totalSecond]
  rw [hm] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h1 (show 0≤(ss.length : Int) by omega)
  exact Int.le_trans h2 (by grind)

/-- A quantitatively robust contradiction. If the average second moment
is at least 9.9*k^2 while the average fourth is at most 1.51*k^4, no
nonempty ensemble of 16-point lists can realize both. -/
theorem uniform_band_moments_impossible (ss : List (List Int)) (k : Int)
    (h16 : ∀ xs ∈ ss, xs.length = 16) (hk : 0 < k) (hn : 0 < ss.length)
    (h2 : 99*(ss.length : Int)*pow2 k ≤ 10*totalSecond ss)
    (h4 : 100*totalFourth ss ≤ 151*(ss.length : Int)*pow4 k) : False := by
  let r : Int := ss.length
  let z : Int := r*pow2 k
  have hz : 0 < z := by
    have hr : 0 < r := by dsimp [r]; omega
    have hk2 := Int.mul_pos hk hk
    change 0 < r*(k*k)
    exact Int.mul_pos hr hk2
  have h2' : 99*z ≤ 10*totalSecond ss := by
    change 99*(r*pow2 k) ≤ 10*totalSecond ss
    exact Int.le_trans (by grind) h2
  have hnn : 0 ≤ 99*z := by omega
  have hnn' : 0 ≤ 10*totalSecond ss := by omega
  have hsq1 := Int.mul_le_mul_of_nonneg_left h2' hnn
  have hsq2 := Int.mul_le_mul_of_nonneg_right h2' hnn'
  have hsq : (99*z)*(99*z) ≤ (10*totalSecond ss)*(10*totalSecond ss) := by
    exact Int.le_trans hsq1 hsq2
  have hE := ensemble_moment_obstruction ss h16
  have hE' := Int.mul_le_mul_of_nonneg_left hE (show (0:Int)≤100 by decide)
  have h4' := Int.mul_le_mul_of_nonneg_left h4
    (show 0≤64*r by dsimp [r]; omega)
  have hz2 := Int.mul_pos hz hz
  have hcontr : 9801*(z*z) ≤ 9664*(z*z) := by
    dsimp [z,r] at hsq hE' h4' ⊢
    unfold pow2 pow4 at *
    grind
  omega

#print axioms HoleTailTransport.ensemble_moment_obstruction
#print axioms HoleTailTransport.uniform_band_moments_impossible


/-- Genuine Sidon witness: two internally owned lags can form a chain
under the difference-only mask. The stronger sum mask is not available. -/
def chainControlA : List Int := [0,2,20,23,28]
def chainControlE : List Int := [0,2]
def chainControlEdges : List SuppressionEdge := [⟨23,20⟩,⟨28,23⟩]

theorem chain_control_sidon : IsSidonSum (fun a => a ∈ chainControlA) := by
  apply (sidon_iff_positive_owners _).mpr
  intro a b c e ha hb hc he hpos hdiff
  simp only [chainControlA,List.mem_cons,List.not_mem_nil,or_false] at ha hb hc he
  omega

theorem chain_control_mask : chainControlEdges.Pairwise
    (DifferenceMask (fun a => a ∈ chainControlE)) := by
  unfold chainControlEdges
  refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ List.Pairwise.nil)
  · intro a ha
    simp at ha
    subst a
    exact ⟨0,2,by decide,by decide,by decide,by decide⟩
  · intro a ha
    simp at ha

theorem chain_control_exact :
    (upperEnds chainControlEdges).length = 1 ∧
    (lowerEnds chainControlEdges).length = 1 ∧
    (chainControlEdges.map edgeLag).sum = 8 := by
  decide

theorem chain_control_no_sum_mask :
    ¬ Reserved (fun a => a ∈ chainControlE) 8 := by
  rintro ⟨u,v,hu,hv,h,_⟩
  simp only [chainControlE,List.mem_cons,List.not_mem_nil,or_false] at hu hv
  omega

theorem sixteen_moment_sharp :
    pow2 (pairMoment pow2 (List.replicate 8 0 ++ List.replicate 8 1)) =
      64*pairMoment pow4 (List.replicate 8 0 ++ List.replicate 8 1) := by decide

#print axioms HoleTailTransport.chain_control_sidon
#print axioms HoleTailTransport.chain_control_mask
#print axioms HoleTailTransport.chain_control_exact
#print axioms HoleTailTransport.chain_control_no_sum_mask
#print axioms HoleTailTransport.sixteen_moment_sharp

end HoleTailTransport
