import Mechanism

set_option warningAsError true

namespace SidonMechanism.OrderedWindowCut

/-- Retain actual pair locations, not independently maximized lag multiplicities. -/
def windowRows (P : Finset (ℤ × ℤ)) (W : ℕ) (s : ℤ) : Finset (ℤ × ℤ) :=
  P.filter fun p => s ≤ p.1 ∧ p.2 ≤ s + (W : ℤ)

theorem mem_windowRows {P : Finset (ℤ × ℤ)} {W : ℕ} {s : ℤ} {p : ℤ × ℤ} :
    p ∈ windowRows P W s ↔ p ∈ P ∧ s ≤ p.1 ∧ p.2 ≤ s + (W : ℤ) := by
  simp [windowRows]

def visible (P : Finset (ℤ × ℤ)) (W : ℕ) : List ℤ → Finset (ℤ × ℤ)
  | [] => ∅
  | s :: ss => windowRows P W s ∪ visible P W ss

def windowTotal (P : Finset (ℤ × ℤ)) (W : ℕ) : List ℤ → ℕ
  | [] => 0
  | s :: ss => (windowRows P W s).card + windowTotal P W ss

def overlapFrom (P : Finset (ℤ × ℤ)) (W : ℕ) (s : ℤ) : List ℤ → ℕ
  | [] => 0
  | t :: ts => (windowRows P W s ∩ windowRows P W t).card + overlapFrom P W t ts

def adjacentOverlap (P : Finset (ℤ × ℤ)) (W : ℕ) : List ℤ → ℕ
  | [] => 0
  | s :: ss => overlapFrom P W s ss

theorem mem_visible {P : Finset (ℤ × ℤ)} {W : ℕ} {p : ℤ × ℤ} (ss : List ℤ) :
    p ∈ visible P W ss ↔ ∃ s ∈ ss, p ∈ windowRows P W s := by
  induction ss with
  | nil => simp [visible]
  | cons s ss ih =>
    simp only [visible, Finset.mem_union, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨t,ht,hp⟩)
      · exact ⟨s,Or.inl rfl,h⟩
      · exact ⟨t,Or.inr ht,hp⟩
    · rintro ⟨t,ht,hp⟩
      rcases ht with rfl | ht
      · exact Or.inl hp
      · exact Or.inr ⟨t,ht,hp⟩

theorem visible_subset (P : Finset (ℤ × ℤ)) (W : ℕ) (ss : List ℤ) :
    visible P W ss ⊆ P := by
  intro p hp
  obtain ⟨s,_,hs⟩ := (mem_visible ss).mp hp
  exact (mem_windowRows.mp hs).1

/-- Interval convexity in the anchor coordinate. -/
theorem between_windows {P : Finset (ℤ × ℤ)} {W : ℕ} {p : ℤ × ℤ}
    {s t u : ℤ} (hst : s ≤ t) (htu : t ≤ u)
    (hs : p ∈ windowRows P W s) (hu : p ∈ windowRows P W u) :
    p ∈ windowRows P W t := by
  obtain ⟨hp,_,hsy⟩ := mem_windowRows.mp hs
  obtain ⟨_,hux,_⟩ := mem_windowRows.mp hu
  exact mem_windowRows.mpr ⟨hp,by omega,by omega⟩

/-- The intersection with the whole remaining union equals the
intersection with the immediately adjacent window. -/
theorem adjacent_intersection (P : Finset (ℤ × ℤ)) (W : ℕ)
    {s t : ℤ} {ts : List ℤ} (hst : s ≤ t)
    (horder : (t :: ts).Pairwise (fun a b : ℤ => a ≤ b)) :
    windowRows P W s ∩ visible P W (t :: ts) =
      windowRows P W s ∩ windowRows P W t := by
  ext p
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hs,htail⟩
    obtain ⟨u,hu,hpu⟩ := (mem_visible (t :: ts)).mp htail
    have htu : t ≤ u := by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_rfl
      · exact List.rel_of_pairwise_cons horder hu
    exact ⟨hs,between_windows hst htu hs hpu⟩
  · rintro ⟨hs,ht⟩
    exact ⟨hs,(mem_visible (t :: ts)).mpr ⟨t,by simp,ht⟩⟩

/-- Exact ordered union budget, including repeated anchors. -/
theorem ordered_telescope (P : Finset (ℤ × ℤ)) (W : ℕ) (ss : List ℤ)
    (horder : ss.Pairwise (fun a b : ℤ => a ≤ b)) :
    windowTotal P W ss = (visible P W ss).card + adjacentOverlap P W ss := by
  induction ss with
  | nil => simp [windowTotal,visible,adjacentOverlap]
  | cons s tail ih =>
    cases tail with
    | nil => simp [windowTotal,visible,adjacentOverlap,overlapFrom]
    | cons t ts =>
      have hst : s ≤ t := List.rel_of_pairwise_cons horder (by simp)
      have htail : (t :: ts).Pairwise (fun a b : ℤ => a ≤ b) := horder.tail
      have hi := ih htail
      have hc := Finset.card_union_add_card_inter
        (windowRows P W s) (visible P W (t :: ts))
      rw [adjacent_intersection P W hst htail] at hc
      change (windowRows P W s).card + windowTotal P W (t :: ts) =
        (windowRows P W s ∪ visible P W (t :: ts)).card +
          ((windowRows P W s ∩ windowRows P W t).card +
            adjacentOverlap P W (t :: ts))
      omega

/-- Adjacent overlap is a genuine shorter anchored interval. -/
theorem overlap_interval (P : Finset (ℤ × ℤ)) (W : ℕ)
    {s t : ℤ} (hst : s ≤ t) :
    windowRows P W s ∩ windowRows P W t =
      P.filter (fun p => t ≤ p.1 ∧ p.2 ≤ s + (W : ℤ)) := by
  ext p
  simp only [Finset.mem_inter,mem_windowRows,Finset.mem_filter]
  constructor
  · rintro ⟨⟨hp,_,hsy⟩,⟨_,htx,_⟩⟩
    exact ⟨hp,htx,hsy⟩
  · rintro ⟨hp,htx,hsy⟩
    exact ⟨⟨hp,by omega,hsy⟩,⟨hp,htx,by omega⟩⟩

/-- Actual middle pairs use each unspent positive lag once, even with
shared left or right endpoints. Imports the corrected parent definition. -/
theorem visible_middle_le {A L R M : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (W : ℕ) (ss : List ℤ) :
    (visible (middlePairs A M W) W ss).card ≤
      (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card := by
  have hsub := visible_subset (middlePairs A M W) W ss
  have hshort : visible (middlePairs A M W) W ss ⊆ shortPairs A W := by
    intro p hp
    have hmid := mem_middlePairs.mp (hsub hp)
    exact mem_shortPairs.mpr ⟨hmid.1,hmid.2.1,hmid.2.2.1,hmid.2.2.2.1⟩
  have hinj : Set.InjOn (fun p : ℤ × ℤ => p.2 - p.1)
      ↑(visible (middlePairs A M W) W ss) :=
    (lag_injOn_shortPairs hA W).mono (Finset.coe_subset.mpr hshort)
  exact Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => p.2 - p.1)
    (fun _ hp => lag_mem_of_middle hA hL hR hLM hRM (hsub hp)) hinj

theorem middle_path_bound {A L R M : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (W : ℕ) (ss : List ℤ) (horder : ss.Pairwise (fun a b : ℤ => a ≤ b)) :
    windowTotal (middlePairs A M W) W ss ≤
      (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card +
        adjacentOverlap (middlePairs A M W) W ss := by
  rw [ordered_telescope _ _ _ horder]
  exact Nat.add_le_add_right (visible_middle_le hA hL hR hLM hRM W ss) _

/-- Exact same-anchor transport into the parent's Finset formulation. -/
theorem windowTotal_eq_finset_sum (P : Finset (ℤ × ℤ)) (W : ℕ)
    (ss : List ℤ) (hnd : ss.Nodup) :
    windowTotal P W ss = ∑ s ∈ ss.toFinset, (windowRows P W s).card := by
  induction ss with
  | nil => simp [windowTotal]
  | cons s ss ih =>
    have hnot : s ∉ ss := (List.nodup_cons.mp hnd).1
    have hnot' : s ∉ ss.toFinset := by simpa using hnot
    rw [windowTotal,List.toFinset_cons,Finset.sum_insert hnot',
      ih (List.nodup_cons.mp hnd).2]

theorem window_card_eq_sum (P : Finset (ℤ × ℤ)) (W : ℕ) (s : ℤ) :
    (windowRows P W s).card =
      ∑ p ∈ P, if s ≤ p.1 ∧ p.2 ≤ s + (W : ℤ) then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp [windowRows]

theorem windowTotal_eq_middleCount (A M : Finset ℤ) (W : ℕ)
    (ss : List ℤ) (hnd : ss.Nodup) :
    windowTotal (middlePairs A M W) W ss = middleCount A ss.toFinset M W := by
  rw [windowTotal_eq_finset_sum _ _ _ hnd]
  simp_rw [window_card_eq_sum]
  rw [Finset.sum_comm]
  unfold middleCount anchorMultiplicity
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.sum_filter]
  simp

/-- A profile-based upper bound on actual overlaps suffices. -/
theorem middleCount_le_overlapBudget {A L R M : Finset ℤ} (hA : IsSidonDiff A)
    (hL : L ⊆ A) (hR : R ⊆ A) (hLM : Disjoint L M) (hRM : Disjoint R M)
    (W O : ℕ) (ss : List ℤ) (horder : ss.Pairwise (fun a b : ℤ => a ≤ b))
    (hnd : ss.Nodup) (hO : adjacentOverlap (middlePairs A M W) W ss ≤ O) :
    middleCount A ss.toFinset M W ≤
      (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card + O := by
  rw [← windowTotal_eq_middleCount A M W ss hnd]
  exact (middle_path_bound hA hL hR hLM hRM W ss horder).trans
    (Nat.add_le_add_left hO _)

/-- Same parent normalized defect; overlap cap and demand remain explicit. -/
theorem overlap_normalizedShortfall_ge {A L R M : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M)
    {W D Δ O : ℕ} (hW : 0 < W) (ss : List ℤ)
    (horder : ss.Pairwise (fun a b : ℤ => a ≤ b)) (hnd : ss.Nodup)
    (hO : adjacentOverlap (middlePairs A M W) W ss ≤ O)
    (hexcess : (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card + O + Δ ≤ D) :
    (Δ : ℝ) / (W : ℝ) ≤ normalizedShortfall D (middleCount A ss.toFinset M W) W := by
  have hJ := middleCount_le_overlapBudget hA hL hR hLM hRM W O ss horder hnd hO
  have hn : middleCount A ss.toFinset M W + Δ ≤ D := by omega
  have hr : (middleCount A ss.toFinset M W : ℝ) + (Δ : ℝ) ≤ (D : ℝ) := by
    exact_mod_cast hn
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  unfold normalizedShortfall
  rw [div_le_iff₀ hW', div_mul_cancel₀ _ (ne_of_gt hW')]
  linarith

theorem sharp_control :
    let P : Finset (ℤ × ℤ) := {(0,1),(0,3),(1,3)}
    windowTotal P 3 [0,1] = 4 ∧ adjacentOverlap P 3 [0,1] = 1 ∧
      (visible P 3 [0,1]).card = 3 := by decide

theorem order_falsifier :
    let P : Finset (ℤ × ℤ) := {(1,2)}
    windowTotal P 2 [0,10,1] ≠
      (visible P 2 [0,10,1]).card + adjacentOverlap P 2 [0,10,1] := by decide

theorem repeated_boundary :
    let P : Finset (ℤ × ℤ) := {(1,2)}
    windowTotal P 2 [0,0,1] = 3 ∧ adjacentOverlap P 2 [0,0,1] = 2 ∧
      (visible P 2 [0,0,1]).card = 1 := by decide

theorem empty_boundary (P : Finset (ℤ × ℤ)) (W : ℕ) :
    windowTotal P W [] = 0 ∧ adjacentOverlap P W [] = 0 ∧ (visible P W []).card = 0 := by
  simp [windowTotal,adjacentOverlap,visible]

#print axioms mem_windowRows
#print axioms mem_visible
#print axioms visible_subset
#print axioms between_windows
#print axioms adjacent_intersection
#print axioms ordered_telescope
#print axioms overlap_interval
#print axioms visible_middle_le
#print axioms middle_path_bound
#print axioms windowTotal_eq_finset_sum
#print axioms window_card_eq_sum
#print axioms windowTotal_eq_middleCount
#print axioms middleCount_le_overlapBudget
#print axioms overlap_normalizedShortfall_ge
#print axioms sharp_control
#print axioms order_falsifier
#print axioms repeated_boundary
#print axioms empty_boundary


/-! Exact occupancy-to-overlap bridge. No distinct-endpoint condition. -/

def pointWindow (A : Finset ℤ) (lo hi : ℤ) : Finset ℤ :=
  A.filter fun x => lo ≤ x ∧ x ≤ hi

theorem mem_pairRows {A : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ pairs A ↔ p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2 := by
  simp [pairs, and_assoc]

theorem mem_pointWindow {A : Finset ℤ} {lo hi x : ℤ} :
    x ∈ pointWindow A lo hi ↔ x ∈ A ∧ lo ≤ x ∧ x ≤ hi := by
  simp [pointWindow]

def localMiddle (A M : Finset ℤ) (lo hi : ℤ) : Finset (ℤ × ℤ) :=
  (pairs (pointWindow A lo hi)).filter fun p => p.1 ∈ M ∨ p.2 ∈ M

theorem localMiddle_eq_filter (A M : Finset ℤ) (W : ℕ) (lo hi : ℤ)
    (hspan : hi-lo ≤ (W : ℤ)) :
    localMiddle A M lo hi =
      (middlePairs A M W).filter (fun p => lo ≤ p.1 ∧ p.2 ≤ hi) := by
  ext p
  simp only [localMiddle,Finset.mem_filter,mem_pairRows,mem_pointWindow,mem_middlePairs]
  constructor
  · rintro ⟨⟨⟨hx,hxl,_⟩,⟨hy,_,hyu⟩,hxy⟩,hm⟩
    exact ⟨⟨hx,hy,hxy,by omega,hm⟩,hxl,hyu⟩
  · rintro ⟨⟨hx,hy,hxy,_,hm⟩,hl,hr⟩
    exact ⟨⟨⟨hx,hl,by omega⟩,⟨hy,by omega,hr⟩,hxy⟩,hm⟩

theorem pairs_mono {X Y : Finset ℤ} (h : X ⊆ Y) : pairs X ⊆ pairs Y := by
  intro p hp
  obtain ⟨hx,hy,hxy⟩ := mem_pairRows.mp hp
  exact mem_pairRows.mpr ⟨h hx,h hy,hxy⟩

theorem pairs_card (V : Finset ℤ) : (pairs V).card = V.card.choose 2 := by
  rw [pairs]
  exact Finset.card_product_filter_lt

theorem localMiddle_eq_sdiff (A M : Finset ℤ) (lo hi : ℤ) :
    localMiddle A M lo hi =
      pairs (pointWindow A lo hi) \ pairs (pointWindow A lo hi \ M) := by
  classical
  ext p
  simp only [localMiddle,Finset.mem_filter,Finset.mem_sdiff,mem_pairRows]
  tauto

/-- A middle-touching pair is any window pair except a pair with both
endpoints outside M. This is exact even if M is not a subset of A. -/
theorem localMiddle_card_eq (A M : Finset ℤ) (lo hi : ℤ) :
    (localMiddle A M lo hi).card + (pointWindow A lo hi \ M).card.choose 2 =
      (pointWindow A lo hi).card.choose 2 := by
  rw [localMiddle_eq_sdiff, ← pairs_card (pointWindow A lo hi \ M),
    ← pairs_card (pointWindow A lo hi)]
  exact Finset.card_sdiff_add_card_eq_card (pairs_mono Finset.sdiff_subset)

theorem window_occupancy (A M : Finset ℤ) (W : ℕ) (s : ℤ) :
    (windowRows (middlePairs A M W) W s).card +
        (pointWindow A s (s+W) \ M).card.choose 2 =
      (pointWindow A s (s+W)).card.choose 2 := by
  unfold windowRows
  rw [← localMiddle_eq_filter A M W s (s+W) (by omega)]
  exact localMiddle_card_eq A M s (s+W)

/-- Exact adjacent intersection occupancy. Reversed endpoints cause
an empty interval and need no extra nonempty hypothesis. -/
theorem overlap_occupancy (A M : Finset ℤ) (W : ℕ) {s t : ℤ} (hst : s ≤ t) :
    (windowRows (middlePairs A M W) W s ∩ windowRows (middlePairs A M W) W t).card +
      (pointWindow A t (s+W) \ M).card.choose 2 =
        (pointWindow A t (s+W)).card.choose 2 := by
  rw [overlap_interval _ _ hst,
    ← localMiddle_eq_filter A M W t (s+W) (by omega)]
  exact localMiddle_card_eq A M t (s+W)

/-- Upper total point count and lower nonmiddle point count give a
genuine local overlap cap, retaining both on the same intersection. -/
theorem overlap_occupancy_upper (A M : Finset ℤ) (W : ℕ)
    {s t : ℤ} (hst : s ≤ t) {C E : ℕ}
    (hC : (pointWindow A t (s+W)).card ≤ C)
    (hE : E ≤ (pointWindow A t (s+W) \ M).card) :
    (windowRows (middlePairs A M W) W s ∩ windowRows (middlePairs A M W) W t).card
      ≤ C.choose 2 - E.choose 2 := by
  have heq := overlap_occupancy A M W hst
  have h₁ := Nat.choose_le_choose 2 hC
  have h₂ := Nat.choose_le_choose 2 hE
  omega

/-- Only adjacent profile inequalities are required; no assumptions at
unselected anchor pairs. Upper and lower counts are independently given. -/
def profileBoundsFrom (A M : Finset ℤ) (W : ℕ)
    (C E : ℤ → ℤ → ℕ) (s : ℤ) : List ℤ → Prop
  | [] => True
  | t :: ts => s ≤ t ∧ (pointWindow A t (s+W)).card ≤ C s t ∧
      E s t ≤ (pointWindow A t (s+W) \ M).card ∧ profileBoundsFrom A M W C E t ts

def profileBoundFrom (C E : ℤ → ℤ → ℕ) (s : ℤ) : List ℤ → ℕ
  | [] => 0
  | t :: ts => ((C s t).choose 2 - (E s t).choose 2) + profileBoundFrom C E t ts

def profileBounds (A M : Finset ℤ) (W : ℕ)
    (C E : ℤ → ℤ → ℕ) : List ℤ → Prop
  | [] => True
  | s :: ss => profileBoundsFrom A M W C E s ss

def profileOverlapBudget (C E : ℤ → ℤ → ℕ) : List ℤ → ℕ
  | [] => 0
  | s :: ss => profileBoundFrom C E s ss

theorem overlapFrom_le_profile (A M : Finset ℤ) (W : ℕ)
    (C E : ℤ → ℤ → ℕ) (s : ℤ) (ss : List ℤ)
    (h : profileBoundsFrom A M W C E s ss) :
    overlapFrom (middlePairs A M W) W s ss ≤ profileBoundFrom C E s ss := by
  induction ss generalizing s with
  | nil => simp [overlapFrom,profileBoundFrom]
  | cons t ts ih =>
    obtain ⟨hst,hC,hE,hrest⟩ := h
    exact Nat.add_le_add (overlap_occupancy_upper A M W hst hC hE)
      (ih t hrest)

theorem profileOverlap_le (A M : Finset ℤ) (W : ℕ)
    (C E : ℤ → ℤ → ℕ) (ss : List ℤ) (h : profileBounds A M W C E ss) :
    adjacentOverlap (middlePairs A M W) W ss ≤ profileOverlapBudget C E ss := by
  cases ss with
  | nil => simp [adjacentOverlap,profileOverlapBudget]
  | cons s ss => exact overlapFrom_le_profile A M W C E s ss h

/-- Full bridge from explicit adjacent point-count envelopes to the
unchanged parent defect. Supplying the uniform envelopes and demand
gap is the remaining Joint2 analytic obligation. -/
theorem profile_shortfall {A L R M : Finset ℤ}
    (hA : IsSidonDiff A) (hL : L ⊆ A) (hR : R ⊆ A)
    (hLM : Disjoint L M) (hRM : Disjoint R M)
    {W D Δ : ℕ} (hW : 0 < W) (ss : List ℤ)
    (horder : ss.Pairwise (fun a b : ℤ => a ≤ b)) (hnd : ss.Nodup)
    (C E : ℤ → ℤ → ℕ) (hprofile : profileBounds A M W C E ss)
    (hexcess : (Finset.Icc 1 (W : ℤ) \ spentDiffs L R W).card +
      profileOverlapBudget C E ss + Δ ≤ D) :
    (Δ : ℝ) / (W : ℝ) ≤ normalizedShortfall D (middleCount A ss.toFinset M W) W :=
  overlap_normalizedShortfall_ge hA hL hR hLM hRM hW ss horder hnd
    (profileOverlap_le A M W C E ss hprofile) hexcess

#print axioms mem_pairRows
#print axioms mem_pointWindow
#print axioms localMiddle_eq_filter
#print axioms pairs_mono
#print axioms pairs_card
#print axioms localMiddle_eq_sdiff
#print axioms localMiddle_card_eq
#print axioms window_occupancy
#print axioms overlap_occupancy
#print axioms overlap_occupancy_upper
#print axioms overlapFrom_le_profile
#print axioms profileOverlap_le
#print axioms profile_shortfall

end SidonMechanism.OrderedWindowCut
