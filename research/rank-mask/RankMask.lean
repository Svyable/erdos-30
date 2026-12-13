import Mathlib

namespace SidonRankMask

def SumUnique (C : Finset ℤ) : Prop :=
  ∀ x ∈ C, ∀ v ∈ C, ∀ x' ∈ C, ∀ v' ∈ C,
    x + v = x' + v' → (x = x' ∧ v = v') ∨ (x = v' ∧ v = x')

def CrossUnique (C B : Finset ℤ) : Prop :=
  ∀ x ∈ C, ∀ v ∈ B, ∀ x' ∈ C, ∀ v' ∈ B,
    x + v = x' + v' → x = x' ∧ v = v'

def row (C : Finset ℤ) (y : ℤ) := C.filter (fun x => 0 < x ∧ x < y)
def upper (B : Finset ℤ) (y : ℤ) := B.filter (fun u => y < u)
def diffs (B : Finset ℤ) :=
  ((B ×ˢ B).filter (fun p => p.1 < p.2)).image (fun p => p.2 - p.1)
def hit (C B : Finset ℤ) (y : ℤ) :=
  (row C y).filter (fun x => x+y ∈ diffs B)

theorem owner_exists {C B : Finset ℤ} {y x : ℤ}
    (hn : ∀ v ∈ B, 0 ≤ v) (hx : x ∈ hit C B y) :
    ∃ u v : ℤ, u ∈ B ∧ v ∈ B ∧ y < u ∧ u-v=x+y := by
  obtain ⟨hrow, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hd
  obtain ⟨hmem,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨hv,hu⟩ := Finset.mem_product.mp hmem
  have hpos := (Finset.mem_filter.mp hrow).2.1
  exact ⟨p.2,p.1,hu,hv,by have := hn p.1 hv; omega,he⟩

/-- At most two represented sums in a row per higher owner mark, even
    without any diameter or scale assumption. -/
theorem hit_le_two (C B : Finset ℤ) (y : ℤ)
    (hn : ∀ v ∈ B, 0 ≤ v)
    (hcompat : ∀ x ∈ C, ∀ v ∈ B, ∀ x' ∈ C, ∀ v' ∈ B,
      x+v=x'+v' → (x=x' ∧ v=v') ∨ (x=v' ∧ v=x')) :
    (hit C B y).card ≤ 2*(upper B y).card := by
  classical
  have ho : ∀ x : {x // x ∈ hit C B y}, ∃ u v : ℤ,
      u ∈ B ∧ v ∈ B ∧ y < u ∧ u-v=x.val+y :=
    fun x => owner_exists hn x.property
  choose u v hu hv hgt he using ho
  let f : {x // x ∈ hit C B y} → {u // u ∈ upper B y} × Bool :=
    fun x => (⟨u x, Finset.mem_filter.mpr ⟨hu x,hgt x⟩⟩, decide (x.val ≤ v x))
  have hf : Function.Injective f := by
    intro x z h
    have hU : u x = u z := congrArg (fun p => p.1.val) h
    have hbit : decide (x.val ≤ v x) = decide (z.val ≤ v z) := congrArg Prod.snd h
    have hxC := (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).1
    have hzC := (Finset.mem_filter.mp (Finset.mem_filter.mp z.property).1).1
    have hsum : x.val + v x = z.val + v z := by
      have h₁ := he x
      have h₂ := he z
      omega
    rcases hcompat _ hxC _ (hv x) _ hzC _ (hv z) hsum with e | e
    · exact Subtype.ext e.1
    · apply Subtype.ext
      by_cases hx : x.val ≤ v x <;> by_cases hz : z.val ≤ v z <;>
        simp [hx,hz] at hbit <;> omega
  simpa [Nat.mul_comm] using Fintype.card_le_of_injective f hf

/-- Cross-color sums have unique ordered ownership, so no factor two. -/
theorem hit_le_one (C B : Finset ℤ) (y : ℤ)
    (hn : ∀ v ∈ B, 0 ≤ v) (hc : CrossUnique C B) :
    (hit C B y).card ≤ (upper B y).card := by
  classical
  have ho : ∀ x : {x // x ∈ hit C B y}, ∃ u v : ℤ,
      u ∈ B ∧ v ∈ B ∧ y < u ∧ u-v=x.val+y :=
    fun x => owner_exists hn x.property
  choose u v hu hv hgt he using ho
  let f : {x // x ∈ hit C B y} → {u // u ∈ upper B y} :=
    fun x => ⟨u x, Finset.mem_filter.mpr ⟨hu x,hgt x⟩⟩
  have hf : Function.Injective f := by
    intro x z h
    have hU : u x = u z := congrArg Subtype.val h
    have hxC := (Finset.mem_filter.mp (Finset.mem_filter.mp x.property).1).1
    have hzC := (Finset.mem_filter.mp (Finset.mem_filter.mp z.property).1).1
    have hsum : x.val + v x = z.val + v z := by
      have h₁ := he x
      have h₂ := he z
      omega
    exact Subtype.ext (hc _ hxC _ (hv x) _ hzC _ (hv z) hsum).1
  simpa using Fintype.card_le_of_injective f hf

def clearRow (C B : Finset ℤ) (y : ℤ) :=
  (row C y).filter (fun x => x+y ∉ diffs C ∧ x+y ∉ diffs B)

/-- A row's non-endpoint-owned slots are priced by ranks, not widths. -/
theorem clear_row_bound (C B : Finset ℤ) (y : ℤ)
    (hC : SumUnique C) (hc : CrossUnique C B)
    (hnC : ∀ v ∈ C, 0 ≤ v) (hnB : ∀ v ∈ B, 0 ≤ v) :
    (row C y).card ≤ (clearRow C B y).card +
       2*(upper C y).card + (upper B y).card := by
  have hsub : row C y ⊆ (clearRow C B y ∪ hit C C y) ∪ hit C B y := by
    intro x hx
    by_cases h1 : x+y ∈ diffs C
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h1⟩))
    by_cases h2 : x+y ∈ diffs B
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx,h2⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h1,h2⟩))
  have h₁ := Finset.card_le_card hsub
  have h₂ := Finset.card_union_le (clearRow C B y ∪ hit C C y) (hit C B y)
  have h₃ := Finset.card_union_le (clearRow C B y) (hit C C y)
  have h₄ := hit_le_two C C y hnC hC
  have h₅ := hit_le_one C B y hnB hc
  omega

def clearSlots (C B : Finset ℤ) (y : ℤ) :=
  (clearRow C B y).image (fun x => x+y)

theorem clearSlots_card (C B : Finset ℤ) (y : ℤ) :
    (clearSlots C B y).card = (clearRow C B y).card := by
  exact Finset.card_image_of_injective _ (by intro x z h; change x+y=z+y at h; omega)

/-- Different rows of the same cluster use disjoint sum slots. -/
theorem clearSlots_disjoint {C B : Finset ℤ} (hC : SumUnique C)
    {y z : ℤ} (hy : y ∈ C) (hz : z ∈ C) (hne : y ≠ z) :
    Disjoint (clearSlots C B y) (clearSlots C B z) := by
  rw [Finset.disjoint_left]
  intro s hs ht
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp hs
  obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp ht
  obtain ⟨hxr,_⟩ := Finset.mem_filter.mp hx
  obtain ⟨hvr,_⟩ := Finset.mem_filter.mp hv
  obtain ⟨hxC,_,hxy⟩ := Finset.mem_filter.mp hxr
  obtain ⟨hvC,_,hvz⟩ := Finset.mem_filter.mp hvr
  rcases hC _ hxC _ hy _ hvC _ hz (he.trans hf.symm) with e | e
  · exact hne e.2
  · omega

/-- Aggregate all certified row counts in a chosen family of upper marks. -/
theorem clearSlots_aggregate (C B T : Finset ℤ) (hC : SumUnique C)
    (hT : T ⊆ C) :
    (T.biUnion (clearSlots C B)).card =
      ∑ y ∈ T, (clearRow C B y).card := by
  classical
  have hd : (T : Set ℤ).PairwiseDisjoint (clearSlots C B) := by
    intro y hy z hz hne
    exact clearSlots_disjoint hC (hT hy) (hT hz) hne
  rw [Finset.card_biUnion hd]
  exact Finset.sum_congr rfl (fun y _ => clearSlots_card C B y)

/-- For a fixed sum row, two realized lags cannot share a lower or an
    upper owner in an ambient signed-Sidon set containing the row marks. -/
theorem middle_row_matching {A : Finset ℤ}
    (hA : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      b-a=d-c → a=b ∧ c=d ∨ a=c ∧ b=d)
    {x z y v u w t : ℤ}
    (hx : x ∈ A) (hz : z ∈ A) (hv : v ∈ A) (hu : u ∈ A)
    (hw : w ∈ A) (ht : t ∈ A)
    (hxz : x ≠ z) (hvu : u-v=x+y) (hwt : t-w=z+y)
    (hdisj : ∀ a ∈ A, a=x ∨ a=z → a≠v ∧ a≠u ∧ a≠w ∧ a≠t) :
    v ≠ w ∧ u ≠ t := by
  constructor
  · intro h
    have he : u-t=x-z := by omega
    rcases hA t ht u hu z hz x hx he with e | e
    · omega
    · exact (hdisj z hz (Or.inr rfl)).2.2.2 e.1.symm
  · intro h
    have he : w-v=x-z := by omega
    rcases hA v hv w hw z hz x hx he with e | e
    · omega
    · exact (hdisj z hz (Or.inr rfl)).1 e.1.symm

end SidonRankMask
#print axioms SidonRankMask.hit_le_two
#print axioms SidonRankMask.hit_le_one
#print axioms SidonRankMask.clear_row_bound
#print axioms SidonRankMask.clearSlots_aggregate
#print axioms SidonRankMask.middle_row_matching
