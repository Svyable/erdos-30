import Lean

/-!
# Simultaneous repair of two individually admissible Sidon insertions

Every pair of individually admissible fresh integer marks can be inserted
together after deleting at most two old marks. The bound is sharp.
The sum, difference and doubled-mark conflicts are kept separate: an
old difference owner cannot coexist with either forced singleton, and
if both singletons occur they already cover the old sum owner.

This finite repair statement does not assert a supply of admissible holes
at near-extremal scales and does not resolve Erdős #30.
-/

namespace SidonTwoHoles

def Sidon (A : Int → Prop) : Prop :=
  ∀ ⦃a b c d⦄, A a → A b → A c → A d → a+b=c+d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c)

def addMark (A : Int → Prop) (x : Int) : Int → Prop := fun z => A z ∨ z=x

def keep (A : Int → Prop) (D : List Int) : Int → Prop := fun z => A z ∧ z ∉ D

theorem mono {A B : Int → Prop} (hA : Sidon A) (h : ∀ z, B z → A z) : Sidon B :=
  fun {_ _ _ _} ha hb hc hd he => hA (h _ ha) (h _ hb) (h _ hc) (h _ hd) he

theorem assemble {A : Int → Prop} {x y : Int} (hlt : x < y)
    (hx : Sidon (addMark A x)) (hy : Sidon (addMark A y))
    (hs : ∀ ⦃u v⦄, A u → A v → x+y ≠ u+v)
    (hd : ∀ ⦃u v⦄, A u → A v → x+v ≠ y+u)
    (hl : ¬ A (2*x-y)) (hr : ¬ A (2*y-x)) :
    Sidon (addMark (addMark A x) y) := by
  have lead {b c d : Int} :
      (A b ∨ b=x ∨ b=y) → (A c ∨ c=x ∨ c=y) → (A d ∨ d=x ∨ d=y) →
      x+b=c+d → (x=c ∧ b=d) ∨ (x=d ∧ b=c) := by
    intro hb hc hd' he
    rcases hb with hb | rfl | rfl <;>
      rcases hc with hc | rfl | rfl <;>
      rcases hd' with hb' | rfl | rfl
    all_goals try (first | exact hx (Or.inr rfl) (Or.inl hb) (Or.inl hc) (Or.inl hb') he
                         | exact hx (Or.inr rfl) (Or.inr rfl) (Or.inl hc) (Or.inl hb') he)
    all_goals try omega
    all_goals grind
  intro a b c d ha hb hc hd' he
  have lift : ∀ {z}, addMark (addMark A x) y z → A z ∨ z=x ∨ z=y := by
    intro z hz
    exact (or_assoc.mp hz)
  by_cases ea : a=x
  · subst a
    exact lead (lift hb) (lift hc) (lift hd') he
  by_cases eb : b=x
  · subst b
    rcases lead (lift ha) (lift hc) (lift hd') (by omega) with h | h
    · exact Or.inr ⟨h.2,h.1⟩
    · exact Or.inl ⟨h.2,h.1⟩
  by_cases ec : c=x
  · subst c
    rcases lead (lift hd') (lift ha) (lift hb) (by omega) with h | h
    · exact Or.inl ⟨h.1.symm,h.2.symm⟩
    · exact Or.inr ⟨h.2.symm,h.1.symm⟩
  by_cases ed : d=x
  · subst d
    rcases lead (lift hc) (lift ha) (lift hb) (by omega) with h | h
    · exact Or.inr ⟨h.1.symm,h.2.symm⟩
    · exact Or.inl ⟨h.2.symm,h.1.symm⟩
  have lift' : ∀ {z}, addMark (addMark A x) y z → z≠x → addMark A y z := by
    intro z hz hn
    rcases lift hz with h | h | h
    · exact Or.inl h
    · exact False.elim (hn h)
    · exact Or.inr h
  exact hy (lift' ha ea) (lift' hb eb) (lift' hc ec) (lift' hd' ed) he


theorem select_sum {A : Int → Prop} (h : Sidon A) (x y : Int) :
    ∃ D : List Int, D.length ≤ 1 ∧ (∀ z ∈ D, A z) ∧
      ∀ ⦃u v⦄, keep A D u → keep A D v → x+y ≠ u+v := by
  by_cases hs : ∃ u v, A u ∧ A v ∧ x+y=u+v
  · obtain ⟨u,v,hu,hv,he⟩ := hs
    refine ⟨[u], by simp, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_singleton] at hz
      simpa [hz] using hu
    · intro a b ha hb hab
      rcases h hu hv ha.1 hb.1 (he.symm.trans hab) with hs | hs
      · exact ha.2 (by simp [hs.1])
      · exact hb.2 (by simp [hs.1])
  · exact ⟨[], by simp, by simp, fun {_ _} ha hb hab => hs ⟨_,_,ha.1,hb.1,hab⟩⟩

theorem select_diff {A : Int → Prop} (h : Sidon A) {x y : Int} (hlt : x < y) :
    ∃ D : List Int, D.length ≤ 1 ∧ (∀ z ∈ D, A z) ∧
      ∀ ⦃u v⦄, keep A D u → keep A D v → x+v ≠ y+u := by
  by_cases hs : ∃ u v, A u ∧ A v ∧ x+v=y+u
  · obtain ⟨u,v,hu,hv,he⟩ := hs
    refine ⟨[u], by simp, ?_, ?_⟩
    · intro z hz
      simp only [List.mem_singleton] at hz
      simpa [hz] using hu
    · intro a b ha hb hab
      rcases h hb.1 hu ha.1 hv (show b+u=a+v by omega) with hs | hs
      · omega
      · exact ha.2 (by simp [hs.2])
  · exact ⟨[], by simp, by simp, fun {_ _} ha hb hab => hs ⟨_,_,ha.1,hb.1,hab⟩⟩

theorem no_diff_left {A : Int → Prop} {x y u v : Int}
    (hlt : x < y) (hx : Sidon (addMark A x)) (hxf : ¬ A x)
    (hl : A (2*x-y)) (hu : A u) (hv : A v) : x+v ≠ y+u := by
  intro he
  rcases hx (Or.inl hv) (Or.inl hl) (Or.inl hu) (Or.inr rfl)
    (show v+(2*x-y)=u+x by omega) with hh | hh
  · omega
  · exact hxf (hh.1 ▸ hv)

theorem no_diff_right {A : Int → Prop} {x y u v : Int}
    (hlt : x < y) (hy : Sidon (addMark A y)) (hyf : ¬ A y)
    (hr : A (2*y-x)) (hu : A u) (hv : A v) : x+v ≠ y+u := by
  intro he
  rcases hy (Or.inl hu) (Or.inl hr) (Or.inl hv) (Or.inr rfl)
    (show u+(2*y-x)=v+y by omega) with hh | hh
  · omega
  · exact hyf (hh.1 ▸ hu)

theorem keep_subset {A : Int → Prop} {D E : List Int}
    (h : ∀ z ∈ E, z ∈ D) {z : Int} (hz : keep A D z) : keep A E z :=
  ⟨hz.1, fun hE => hz.2 (h _ hE)⟩

theorem repair {A : Int → Prop} {x y : Int} (hlt : x < y)
    (hx : Sidon (addMark A x)) (hy : Sidon (addMark A y))
    (hxf : ¬ A x) (hyf : ¬ A y) :
    ∃ D : List Int, D.length ≤ 2 ∧ (∀ z ∈ D, A z) ∧
      Sidon (addMark (addMark (keep A D) x) y) := by
  have hA : Sidon A := mono hx (fun _ h => Or.inl h)
  have done (D : List Int)
      (hs : ∀ ⦃u v⦄, keep A D u → keep A D v → x+y ≠ u+v)
      (hd : ∀ ⦃u v⦄, keep A D u → keep A D v → x+v ≠ y+u)
      (hl : ¬ keep A D (2*x-y)) (hr : ¬ keep A D (2*y-x)) :
      Sidon (addMark (addMark (keep A D) x) y) :=
    assemble hlt
      (mono hx (fun _ h => h.elim (fun h => Or.inl h.1) Or.inr))
      (mono hy (fun _ h => h.elim (fun h => Or.inl h.1) Or.inr))
      hs hd hl hr
  obtain ⟨S,hS,hSA,hSum⟩ := select_sum hA x y
  by_cases hl : A (2*x-y)
  · by_cases hr : A (2*y-x)
    · refine ⟨[2*x-y, 2*y-x], by simp, ?_, done _ ?_ ?_ ?_ ?_⟩
      · intro z hz
        simp at hz
        rcases hz with rfl | rfl
        · exact hl
        · exact hr
      · intro a b ha hb he
        rcases hA hl hr ha.1 hb.1 (show (2*x-y)+(2*y-x)=a+b by omega) with h | h
        · exact ha.2 (by simp [h.1])
        · exact hb.2 (by simp [h.1])
      · exact fun {_ _} ha hb => no_diff_left hlt hx hxf hl ha.1 hb.1
      · exact fun h => h.2 (by simp)
      · exact fun h => h.2 (by simp)
    · refine ⟨(2*x-y)::S, by simp; omega, ?_, done _ ?_ ?_ ?_ ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hl
        · exact hSA _ hz
      · exact fun {_ _} ha hb => hSum (keep_subset (fun _ h => List.mem_cons_of_mem _ h) ha)
          (keep_subset (fun _ h => List.mem_cons_of_mem _ h) hb)
      · exact fun {_ _} ha hb => no_diff_left hlt hx hxf hl ha.1 hb.1
      · exact fun h => h.2 (by simp)
      · exact fun h => hr h.1
  · by_cases hr : A (2*y-x)
    · refine ⟨(2*y-x)::S, by simp; omega, ?_, done _ ?_ ?_ ?_ ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hr
        · exact hSA _ hz
      · exact fun {_ _} ha hb => hSum (keep_subset (fun _ h => List.mem_cons_of_mem _ h) ha)
          (keep_subset (fun _ h => List.mem_cons_of_mem _ h) hb)
      · exact fun {_ _} ha hb => no_diff_right hlt hy hyf hr ha.1 hb.1
      · exact fun h => hl h.1
      · exact fun h => h.2 (by simp)
    · obtain ⟨D,hD,hDA,hDiff⟩ := select_diff hA hlt
      refine ⟨S++D, by simp; omega, ?_, done _ ?_ ?_ ?_ ?_⟩
      · intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hSA _ hz
        · exact hDA _ hz
      · exact fun {_ _} ha hb => hSum (keep_subset (fun _ h => List.mem_append_left _ h) ha)
          (keep_subset (fun _ h => List.mem_append_left _ h) hb)
      · exact fun {_ _} ha hb => hDiff (keep_subset (fun _ h => List.mem_append_right _ h) ha)
          (keep_subset (fun _ h => List.mem_append_right _ h) hb)
      · exact fun h => hl h.1
      · exact fun h => hr h.1

#print axioms assemble
#print axioms repair

private def sharpA (z : Int) : Prop := z = 0 ∨ z = 3

theorem repair_sharp :
    ∃ (A : Int → Prop) (x y : Int), x < y ∧ ¬ A x ∧ ¬ A y ∧
      Sidon (addMark A x) ∧ Sidon (addMark A y) ∧
      ∀ D : List Int, Sidon (addMark (addMark (keep A D) x) y) → 2 ≤ D.length := by
  refine ⟨sharpA,1,2,by decide,by simp [sharpA],by simp [sharpA],?_,?_,?_⟩
  · intro a b c d ha hb hc hd he
    simp only [addMark, sharpA] at ha hb hc hd
    grind
  · intro a b c d ha hb hc hd he
    simp only [addMark, sharpA] at ha hb hc hd
    grind
  · intro D h
    have h0 : (0 : Int) ∈ D := by
      by_cases hz : (0 : Int) ∈ D
      · exact hz
      exfalso
      have H := h (a := 1) (b := 1) (c := 2) (d := 0)
        (Or.inl (Or.inr rfl)) (Or.inl (Or.inr rfl))
        (Or.inr rfl) (Or.inl (Or.inl ⟨Or.inl rfl,hz⟩)) (by decide)
      omega
    have h3 : (3 : Int) ∈ D := by
      by_cases hz : (3 : Int) ∈ D
      · exact hz
      exfalso
      have H := h (a := 2) (b := 2) (c := 1) (d := 3)
        (Or.inr rfl) (Or.inr rfl)
        (Or.inl (Or.inr rfl)) (Or.inl (Or.inl ⟨Or.inr rfl,hz⟩)) (by decide)
      omega
    cases D with
    | nil => simp at h0
    | cons a tail =>
      cases tail with
      | nil =>
        simp at h0 h3
        omega
      | cons b tail => simp

#print axioms repair_sharp


/-- A missing midpoint sum is enough for a net gain: only one old mark need be deleted. -/
theorem repair_one_of_missing_sum {A : Int → Prop} {x y : Int} (hlt : x < y)
    (hx : Sidon (addMark A x)) (hy : Sidon (addMark A y))
    (hxf : ¬ A x) (hyf : ¬ A y)
    (hSum : ∀ ⦃u v⦄, A u → A v → x+y ≠ u+v) :
    ∃ D : List Int, D.length ≤ 1 ∧ (∀ z ∈ D, A z) ∧
      Sidon (addMark (addMark (keep A D) x) y) := by
  have hA : Sidon A := mono hx (fun _ h => Or.inl h)
  have done (D : List Int)
      (hd : ∀ ⦃u v⦄, keep A D u → keep A D v → x+v ≠ y+u)
      (hl : ¬ keep A D (2*x-y)) (hr : ¬ keep A D (2*y-x)) :
      Sidon (addMark (addMark (keep A D) x) y) :=
    assemble hlt
      (mono hx (fun _ h => h.elim (fun h => Or.inl h.1) Or.inr))
      (mono hy (fun _ h => h.elim (fun h => Or.inl h.1) Or.inr))
      (fun {_ _} hu hv => hSum hu.1 hv.1) hd hl hr
  have simple {z : Int} (hz : A z) : ∀ w ∈ [z], A w := by
    intro w hw
    simp only [List.mem_singleton] at hw
    exact hw ▸ hz
  by_cases hl : A (2*x-y)
  · have hr : ¬ A (2*y-x) := fun hr => hSum hl hr (by omega)
    exact ⟨[2*x-y], by simp, simple hl,
      done _ (fun {_ _} ha hb => no_diff_left hlt hx hxf hl ha.1 hb.1)
        (fun h => h.2 (by simp)) (fun h => hr h.1)⟩
  · by_cases hr : A (2*y-x)
    · exact ⟨[2*y-x], by simp, simple hr,
        done _ (fun {_ _} ha hb => no_diff_right hlt hy hyf hr ha.1 hb.1)
          (fun h => hl h.1) (fun h => h.2 (by simp))⟩
    · obtain ⟨D,hD,hDA,hDiff⟩ := select_diff hA hlt
      exact ⟨D,hD,hDA,done D hDiff (fun h => hl h.1) (fun h => hr h.1)⟩

#print axioms repair_one_of_missing_sum

end SidonTwoHoles
