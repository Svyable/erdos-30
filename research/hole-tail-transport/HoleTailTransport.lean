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

end HoleTailTransport
