import Erdos30
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Exact reflected-endpoint ownership obstruction

Both clusters have nonnegative offsets. Their cross sums are injective,
and each cluster is Sidon. No diameter hypothesis. The highest rows
force many cross sums not owned by *either* internal difference set.

Unlike the cumulative shell-count relaxation, the theorem uses exact
owner values, including the top vertex and the other child.
-/

namespace Erdos30.WrapRank
open Finset

def tail (A : Finset ℕ) (t : ℕ) : Finset ℕ := A.filter (fun x => t ≤ x)

def posDiffs (A : Finset ℕ) : Finset ℕ :=
  ((A ×ˢ A).filter fun p => p.1 < p.2).image (fun p => p.2-p.1)

def cross (L R : Finset ℕ) : Finset ℕ :=
  (L ×ˢ R).image (fun p => p.1+p.2)

def CrossInj (L R : Finset ℕ) : Prop :=
  Set.InjOn (fun p : ℕ × ℕ => p.1+p.2) (↑(L ×ˢ R))

def unowned (L R : Finset ℕ) : Finset ℕ :=
  cross L R \ (posDiffs L ∪ posDiffs R)

theorem diff_owner {A : Finset ℕ} {s : ℕ} (hs : s∈posDiffs A) :
    ∃ x ∈ A, ∃ y ∈ A, x<y ∧ x+s=y := by
  obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp hs
  obtain ⟨hp,hlt⟩ := mem_filter.mp hp
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact ⟨x,hx,y,hy,hlt,by omega⟩

theorem cross_inj_swap {L R : Finset ℕ} (h : CrossInj L R) :
    CrossInj R L := by
  intro p hp q hq he
  have hp' : p.swap ∈ L ×ˢ R := by
    obtain ⟨hp1,hp2⟩ := mem_product.mp hp
    exact mem_product.mpr ⟨hp2,hp1⟩
  have hq' : q.swap ∈ L ×ˢ R := by
    obtain ⟨hq1,hq2⟩ := mem_product.mp hq
    exact mem_product.mpr ⟨hq2,hq1⟩
  have hh : p.swap=q.swap := h hp' hq' (by
    change p.1+p.2=q.1+q.2 at he
    change p.2+p.1=q.2+q.1
    omega)
  exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)

theorem cross_swap (L R : Finset ℕ) : cross L R = cross R L := by
  ext n
  constructor
  · intro hn
    obtain ⟨p,hp,he⟩ := mem_image.mp hn
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨p.swap,mem_product.mpr ⟨h2,h1⟩,by
      change p.1+p.2=n at he
      change p.2+p.1=n
      omega⟩
  · intro hn
    obtain ⟨p,hp,he⟩ := mem_image.mp hn
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact mem_image.mpr ⟨p.swap,mem_product.mpr ⟨h2,h1⟩,by
      change p.1+p.2=n at he
      change p.2+p.1=n
      omega⟩

theorem unowned_swap (L R : Finset ℕ) : unowned L R = unowned R L := by
  unfold unowned
  rw [cross_swap L R, union_comm]

/-- Fix a left mark l. A same-side owner y=x+l+r has at most one
cell in this row for each y: cross-sum injectivity on x+r. -/
theorem same_row_cap (L R : Finset ℕ) (l t : ℕ)
    (hcross : CrossInj L R) (ht : t≤l) :
    (R.filter fun r => l+r ∈ posDiffs L).card ≤ (tail L t).card := by
  classical
  let P := R.filter fun r => l+r ∈ posDiffs L
  have hex : ∀ r : ↥P, ∃ x ∈ L, ∃ y ∈ L, x<y ∧ x+(l+(r:ℕ))=y := by
    intro r
    exact diff_owner (mem_filter.mp r.property).2
  choose x hx y hy hxy he using hex
  let f : ↥P → ↥(tail L t) := fun r =>
    ⟨y r,mem_filter.mpr ⟨hy r,by have hh := he r; omega⟩⟩
  have hf : Function.Injective f := by
    intro r s hs
    have hyEq : y r = y s := congrArg Subtype.val hs
    have hr := (mem_filter.mp r.property).1
    have hsr := (mem_filter.mp s.property).1
    have hsum : x r+(r:ℕ)=x s+(s:ℕ) := by
      have h1 := he r
      have h2 := he s
      omega
    have hpair := hcross
      (show (x r,(r:ℕ))∈L×ˢR from mem_product.mpr ⟨hx r,hr⟩)
      (show (x s,(s:ℕ))∈L×ˢR from mem_product.mpr ⟨hx s,hsr⟩)
      hsum
    exact Subtype.ext (congrArg Prod.snd hpair)
  simpa [P] using Fintype.card_le_of_injective f hf

/-- Opposite-side owner y=x+l+r has at most two cells per y,
because x+r is a Sidon sum in the opposite cluster. -/
theorem other_row_cap (_L R : Finset ℕ) (l t : ℕ)
    (hR : IsSidon (R : Set ℕ)) (ht : t≤l) :
    (R.filter fun r => l+r ∈ posDiffs R).card ≤ 2*(tail R t).card := by
  classical
  let P := R.filter fun r => l+r ∈ posDiffs R
  have hex : ∀ r : ↥P, ∃ x ∈ R, ∃ y ∈ R, x<y ∧ x+(l+(r:ℕ))=y := by
    intro r
    exact diff_owner (mem_filter.mp r.property).2
  choose x hx y hy hxy he using hex
  let f : ↥P → ↥(tail R t) × Bool := fun r =>
    (⟨y r,mem_filter.mpr ⟨hy r,by have hh := he r; omega⟩⟩,decide ((r:ℕ)≤x r))
  have hf : Function.Injective f := by
    intro r s hs
    have hyEq : y r = y s := congrArg (fun p => p.1.val) hs
    have hbit : decide ((r:ℕ)≤x r) = decide ((s:ℕ)≤x s) := congrArg Prod.snd hs
    have hr := (mem_filter.mp r.property).1
    have hsr := (mem_filter.mp s.property).1
    have hsum : (r:ℕ)+x r=(s:ℕ)+x s := by
      have h1 := he r
      have h2 := he s
      omega
    rcases hR (r:ℕ) hr (s:ℕ) hsr (x r) (hx r) (x s) (hx s) hsum with hh|hh
    · exact Subtype.ext hh.1
    · apply Subtype.ext
      by_cases hle : (r:ℕ)≤x r
      · have hsle : (s:ℕ)≤x s := by
          rw [decide_eq_true hle] at hbit
          exact of_decide_eq_true hbit.symm
        omega
      · have hsn : ¬ (s:ℕ)≤x s := by
          rw [decide_eq_false hle] at hbit
          exact of_decide_eq_false hbit.symm
        omega
  have hcard := Fintype.card_le_of_injective f hf
  simpa [P,Nat.mul_comm] using hcard

theorem good_row_cap (L R : Finset ℕ) (l t : ℕ)
    (hR : IsSidon (R : Set ℕ)) (hcross : CrossInj L R) (ht : t≤l) :
    (R.filter fun r => l+r ∈ posDiffs L ∪ posDiffs R).card ≤
      (tail L t).card+2*(tail R t).card := by
  let P := R.filter fun r => l+r ∈ posDiffs L
  let Q := R.filter fun r => l+r ∈ posDiffs R
  have he : (R.filter fun r => l+r ∈ posDiffs L ∪ posDiffs R)=P∪Q := by
    ext r
    simp [P,Q,and_or_left]
  rw [he]
  exact (card_union_le P Q).trans
    (Nat.add_le_add (same_row_cap L R l t hcross ht) (other_row_cap L R l t hR ht))

/-- Every high left row spends at most the same-side tail plus twice
the opposite-side tail. All unowned cells have distinct actual sums. -/
theorem tail_capacity (L R : Finset ℕ) (t : ℕ)
    (hR : IsSidon (R : Set ℕ)) (hcross : CrossInj L R) :
    (tail L t).card*R.card ≤ (unowned L R).card+
      (tail L t).card*((tail L t).card+2*(tail R t).card) := by
  classical
  let H := tail L t
  let P := H ×ˢ R
  let Good := P.filter fun p => p.1+p.2 ∈ posDiffs L ∪ posDiffs R
  let Bad := P.filter fun p => p.1+p.2 ∉ posDiffs L ∪ posDiffs R
  have hpart : Good.card+Bad.card=P.card :=
    card_filter_add_card_filter_not _
  have hmap : Set.MapsTo Prod.fst (Good : Set (ℕ×ℕ)) (H : Set ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have hfib : ∀ l∈H, (Good.filter fun p => p.1=l).card ≤
        H.card+2*(tail R t).card := by
    intro l hl
    have htl := (mem_filter.mp hl).2
    have he : Good.filter (fun p=>p.1=l) =
        (R.filter fun r=>l+r∈posDiffs L∪posDiffs R).image (fun r=>(l,r)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hp,hgood⟩ := mem_filter.mp hp
        obtain ⟨_,hr⟩ := mem_product.mp hp
        exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨hr,by simpa only [←he] using hgood⟩,
          Prod.ext he.symm rfl⟩
      · intro hp
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
        obtain ⟨hr,hgood⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hgood⟩,rfl⟩
    rw [he]
    exact card_image_le.trans (good_row_cap L R l t hR hcross htl)
  have hGood : Good.card ≤ H.card*(H.card+2*(tail R t).card) := by
    rw [card_eq_sum_card_fiberwise hmap]
    calc
      _ ≤ ∑ _l∈H, (H.card+2*(tail R t).card) := sum_le_sum hfib
      _ = _ := by simp
  have hBad : Bad.card ≤ (unowned L R).card := by
    apply card_le_card_of_injOn (fun p : ℕ×ℕ => p.1+p.2)
    · intro p hp
      obtain ⟨hp,hno⟩ := mem_filter.mp hp
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      have hlL : p.1∈L := (mem_filter.mp hl).1
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨p,mem_product.mpr ⟨hlL,hr⟩,rfl⟩,hno⟩
    · intro p hp q hq he
      have hp' := mem_product.mp (mem_filter.mp hp).1
      have hq' := mem_product.mp (mem_filter.mp hq).1
      exact hcross (mem_product.mpr ⟨(mem_filter.mp hp'.1).1,hp'.2⟩)
        (mem_product.mpr ⟨(mem_filter.mp hq'.1).1,hq'.2⟩) he
  have hP : P.card = H.card*R.card := card_product H R
  change H.card*R.card ≤ (unowned L R).card+H.card*(H.card+2*(tail R t).card)
  omega

theorem exists_tail_card (S : Finset ℕ) (h : ℕ) (hpos : 0<h)
    (hle : h≤S.card) : ∃ t∈S, (tail S t).card=h := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  have hn : S.Nonempty := card_pos.mp (by omega)
  let a := S.min' hn
  have ha : a∈S := min'_mem S hn
  by_cases heq : h=S.card
  · refine ⟨a,ha,?_⟩
    have ht : tail S a=S := by
      ext z
      constructor
      · intro hz
        exact (mem_filter.mp hz).1
      · intro hz
        exact mem_filter.mpr ⟨hz,min'_le S z hz⟩
    rw [ht,heq]
  · have hsub : S.erase a ⊂ S := erase_ssubset ha
    have hc := card_erase_of_mem ha
    obtain ⟨t,ht,hct⟩ := ih (S.erase a) hsub (by omega)
    have htS := (mem_erase.mp ht).2
    have hat : a<t := lt_of_le_of_ne (min'_le S t htS) (Ne.symm (mem_erase.mp ht).1)
    have htail : tail S t = tail (S.erase a) t := by
      ext z
      constructor
      · intro hz
        obtain ⟨hz,htz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,hz⟩,htz⟩
      · intro hz
        obtain ⟨hz,htz⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨(mem_erase.mp hz).2,htz⟩
    exact ⟨t,htS,htail ▸ hct⟩

theorem tail_mono_threshold (S : Finset ℕ) {t u : ℕ} (htu : t≤u) :
    tail S u ⊆ tail S t := by
  intro x hx
  obtain ⟨hx,hux⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,htu.trans hux⟩

/-- The rank obstruction has no diameter parameter.
Choose the side with the larger h-th largest offset. -/
theorem balanced_rank_deficit (L R : Finset ℕ) (m h : ℕ)
    (hLcard : L.card=m) (hRcard : R.card=m)
    (hL : IsSidon (L : Set ℕ)) (hR : IsSidon (R : Set ℕ))
    (hcross : CrossInj L R) (hpos : 0<h) (hle : h≤m) :
    h*m ≤ (unowned L R).card+3*h*h := by
  obtain ⟨t,_,ht⟩ := exists_tail_card L h hpos (by omega)
  obtain ⟨u,_,hu⟩ := exists_tail_card R h hpos (by omega)
  rcases le_total u t with hut | htu
  · have hh := tail_capacity L R t hR hcross
    have hrt : (tail R t).card≤h := by
      rw [←hu]
      exact card_le_card (tail_mono_threshold R hut)
    rw [ht,hRcard] at hh
    have hm := Nat.mul_le_mul_left h (show h+2*(tail R t).card≤3*h by omega)
    nlinarith
  · have hh := tail_capacity R L u hL (cross_inj_swap hcross)
    have hlt : (tail L u).card≤h := by
      rw [←ht]
      exact card_le_card (tail_mono_threshold L htu)
    rw [hu,hLcard,←unowned_swap L R] at hh
    have hm := Nat.mul_le_mul_left h (show h+2*(tail L u).card≤3*h by omega)
    nlinarith

/-- A clean absolute quadratic lower bound (m≥12). -/
theorem balanced_quadratic (L R : Finset ℕ) (m : ℕ)
    (hm : 12≤m) (hLcard : L.card=m) (hRcard : R.card=m)
    (hL : IsSidon (L : Set ℕ)) (hR : IsSidon (R : Set ℕ))
    (hcross : CrossInj L R) :
    m*m ≤ 24*(unowned L R).card := by
  let h := m/6
  have hh : 0<h := by dsimp [h]; omega
  have hhm : h≤m := by dsimp [h]; omega
  have hcap := balanced_rank_deficit L R m h hLcard hRcard hL hR hcross hh hhm
  have h6 : 6*h≤m := by dsimp [h]; omega
  have h12 : m≤12*h := by dsimp [h]; omega
  have hmul := Nat.mul_le_mul_left h h6
  have hmul2 := Nat.mul_le_mul_right m h12
  nlinarith

#print axioms Erdos30.WrapRank.diff_owner
#print axioms Erdos30.WrapRank.cross_inj_swap
#print axioms Erdos30.WrapRank.cross_swap
#print axioms Erdos30.WrapRank.unowned_swap
#print axioms Erdos30.WrapRank.same_row_cap
#print axioms Erdos30.WrapRank.other_row_cap
#print axioms Erdos30.WrapRank.good_row_cap
#print axioms Erdos30.WrapRank.tail_capacity
#print axioms Erdos30.WrapRank.exists_tail_card
#print axioms Erdos30.WrapRank.tail_mono_threshold
#print axioms Erdos30.WrapRank.balanced_rank_deficit
#print axioms Erdos30.WrapRank.balanced_quadratic


/-- Count ordered pairs above the diagonal by the exact row fibers. -/
def upperPairs (H J : Finset ℕ) : Finset (ℕ×ℕ) :=
  (H ×ˢ J).filter (fun p=>p.1≤p.2)

theorem sum_tail_pairs (H J : Finset ℕ) :
    (∑ l∈H, (tail J l).card)=(upperPairs H J).card := by
  classical
  have hmap : Set.MapsTo Prod.fst (upperPairs H J : Set (ℕ×ℕ)) (H : Set ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  rw [card_eq_sum_card_fiberwise hmap]
  apply sum_congr rfl
  intro l hl
  have he : (upperPairs H J).filter (fun p=>p.1=l) =
      (tail J l).image (fun r=>(l,r)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,he⟩ := mem_filter.mp hp
      obtain ⟨hp,hle⟩ := mem_filter.mp hp
      obtain ⟨_,hr⟩ := mem_product.mp hp
      exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨hr,by omega⟩,Prod.ext he.symm rfl⟩
    · intro hp
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
      obtain ⟨hr,hle⟩ := mem_filter.mp hr
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hle⟩,rfl⟩
  rw [he,card_image_of_injective]
  intro a b e
  exact congrArg Prod.snd e

/-- Opposite ordered half-grids share precisely the diagonal. -/
theorem sum_tail_cross (H J : Finset ℕ) :
    (∑ l∈H, (tail J l).card)+(∑ r∈J, (tail H r).card) =
      H.card*J.card+(H∩J).card := by
  classical
  let P := upperPairs H J
  let Q := (upperPairs J H).image Prod.swap
  have hQ : Q.card=(upperPairs J H).card := by
    apply card_image_of_injective
    intro p q he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  have hQmem : ∀ p : ℕ×ℕ, p∈Q ↔ p.1∈H ∧ p.2∈J ∧ p.2≤p.1 := by
    intro p
    constructor
    · intro hp
      obtain ⟨a,ha,he⟩ := mem_image.mp hp
      obtain ⟨ha,hle⟩ := mem_filter.mp ha
      obtain ⟨h1,h2⟩ := mem_product.mp ha
      rw [←he]
      exact ⟨h2,h1,hle⟩
    · rintro ⟨h1,h2,hle⟩
      exact mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,hle⟩,by simp⟩
  have hu : P∪Q=H×ˢJ := by
    ext p
    simp only [mem_union, hQmem, P, upperPairs, mem_filter, mem_product]
    constructor
    · rintro (⟨h1,h2⟩|⟨h1,h2,h3⟩)
      · exact h1
      · exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩
      rcases le_total p.1 p.2 with he|he
      · exact Or.inl ⟨⟨h1,h2⟩,he⟩
      · exact Or.inr ⟨h1,h2,he⟩
  have hi : P∩Q=(H∩J).image (fun x=>(x,x)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨h1,h2⟩ := mem_inter.mp hp
      obtain ⟨hmem,hle⟩ := mem_filter.mp h1
      obtain ⟨hH,hJ⟩ := mem_product.mp hmem
      have hge := (hQmem p).mp h2
      have he : p.1=p.2 := le_antisymm hle hge.2.2
      exact mem_image.mpr ⟨p.1,mem_inter.mpr ⟨hH,he ▸ hJ⟩,Prod.ext rfl he⟩
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨h1,h2⟩ := mem_inter.mp ha
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨h1,h2⟩,le_rfl⟩,
        (hQmem (a,a)).mpr ⟨h1,h2,le_rfl⟩⟩
  have hic : (P∩Q).card=(H∩J).card := by
    rw [hi,card_image_of_injective]
    intro a b he
    exact congrArg Prod.fst he
  have hc := card_union_add_card_inter P Q
  rw [hu,hic,card_product,hQ] at hc
  rw [sum_tail_pairs,sum_tail_pairs]
  exact hc.symm

theorem sum_tail_same (H : Finset ℕ) :
    2*(∑ l∈H,(tail H l).card)=H.card*H.card+H.card := by
  have hh := sum_tail_cross H H
  rw [inter_self] at hh
  omega

theorem nested_tail (A : Finset ℕ) {t l : ℕ} (h : t≤l) :
    tail A l=tail (tail A t) l := by
  ext x
  simp only [tail,mem_filter]
  constructor
  · rintro ⟨hx,hx'⟩
    exact ⟨⟨hx,h.trans hx'⟩,hx'⟩
  · rintro ⟨⟨hx,_⟩,hx'⟩
    exact ⟨hx,hx'⟩

def goodGrid (L R H J : Finset ℕ) : Finset (ℕ×ℕ) :=
  (H×ˢJ).filter (fun p=>p.1+p.2∈posDiffs L∪posDiffs R)

theorem goodGrid_swap (L R H J : Finset ℕ) :
    (goodGrid L R H J).card=(goodGrid R L J H).card := by
  have he : (goodGrid L R H J).image Prod.swap=goodGrid R L J H := by
    ext p
    constructor
    · intro hp
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hgood⟩ := mem_filter.mp ha
      obtain ⟨h1,h2⟩ := mem_product.mp ha
      refine mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,?_⟩
      simpa [Nat.add_comm,union_comm] using hgood
    · intro hp
      obtain ⟨hp,hgood⟩ := mem_filter.mp hp
      obtain ⟨h1,h2⟩ := mem_product.mp hp
      refine mem_image.mpr ⟨p.swap,mem_filter.mpr ⟨mem_product.mpr ⟨h2,h1⟩,?_⟩,by simp⟩
      simpa [Nat.add_comm,union_comm] using hgood
  rw [←he,card_image_of_injective]
  intro a b h
  exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

theorem high_good_cap (L R : Finset ℕ) (t : ℕ)
    (hR : IsSidon (R : Set ℕ)) (hcross : CrossInj L R) :
    let H := tail L t
    let J := tail R t
    (goodGrid L R H R).card ≤
      (∑ l∈H,(tail H l).card)+2*(∑ l∈H,(tail J l).card) := by
  intro H J
  let G := goodGrid L R H R
  have hmap : Set.MapsTo Prod.fst (G : Set (ℕ×ℕ)) (H : Set ℕ) := by
    intro p hp
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have hfib : ∀ l∈H, (G.filter fun p=>p.1=l).card ≤
      (tail H l).card+2*(tail J l).card := by
    intro l hl
    have ht := (mem_filter.mp hl).2
    have he : G.filter (fun p=>p.1=l) =
        (R.filter fun r=>l+r∈posDiffs L∪posDiffs R).image (fun r=>(l,r)) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hp,he⟩ := mem_filter.mp hp
        obtain ⟨hp,hgood⟩ := mem_filter.mp hp
        obtain ⟨_,hr⟩ := mem_product.mp hp
        exact mem_image.mpr ⟨p.2,mem_filter.mpr ⟨hr,by simpa only [←he] using hgood⟩,
          Prod.ext he.symm rfl⟩
      · intro hp
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hp
        obtain ⟨hr,hgood⟩ := mem_filter.mp hr
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hl,hr⟩,hgood⟩,rfl⟩
    rw [he]
    have h := good_row_cap L R l l hR hcross le_rfl
    rw [nested_tail L ht,nested_tail R ht] at h
    exact card_image_le.trans h
  change G.card ≤ _
  rw [card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ l∈H, ((tail H l).card+2*(tail J l).card) := sum_le_sum hfib
    _ = _ := by rw [sum_add_distrib,Finset.mul_sum]

/-- Both high families, counted on the SAME cross-sum grid. The
intersection H×J is charged once, not twice. -/
theorem bilateral_rank_budget (L R : Finset ℕ) (t : ℕ)
    (hL : IsSidon (L : Set ℕ)) (hR : IsSidon (R : Set ℕ))
    (hcross : CrossInj L R) :
    let H := tail L t
    let J := tail R t
    2*(H.card*R.card+L.card*J.card) ≤ 2*(unowned L R).card+
      (H.card+J.card)^2+4*H.card*J.card+(H.card+J.card)+4*(H∩J).card := by
  intro H J
  let P := H×ˢR
  let Q := L×ˢJ
  let U := P∪Q
  let G := U.filter (fun p=>p.1+p.2∈posDiffs L∪posDiffs R)
  let B := U.filter (fun p=>p.1+p.2∉posDiffs L∪posDiffs R)
  have hH : H⊆L := filter_subset _ _
  have hJ : J⊆R := filter_subset _ _
  have hi : P∩Q=H×ˢJ := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,hq⟩ := mem_inter.mp hp
      exact mem_product.mpr ⟨(mem_product.mp hp).1,(mem_product.mp hq).2⟩
    · intro hp
      obtain ⟨hl,hr⟩ := mem_product.mp hp
      exact mem_inter.mpr ⟨mem_product.mpr ⟨hl,hJ hr⟩,mem_product.mpr ⟨hH hl,hr⟩⟩
  have hu : U.card+H.card*J.card=H.card*R.card+L.card*J.card := by
    have h := card_union_add_card_inter P Q
    rw [hi] at h
    simpa only [P,Q,U,card_product] using h
  have hpart : G.card+B.card=U.card := card_filter_add_card_filter_not _
  have hg : G⊆goodGrid L R H R ∪ goodGrid L R L J := by
    intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    rcases mem_union.mp hp with hp|hp
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,he⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,he⟩)
  have hG := (card_le_card hg).trans (card_union_le _ _)
  have hb : B.card≤(unowned L R).card := by
    apply card_le_card_of_injOn (fun p : ℕ×ℕ=>p.1+p.2)
    · intro p hp
      obtain ⟨hp,hno⟩ := mem_filter.mp hp
      have hp' : p∈L×ˢR := by
        rcases mem_union.mp hp with hp|hp
        · exact mem_product.mpr ⟨hH (mem_product.mp hp).1,(mem_product.mp hp).2⟩
        · exact mem_product.mpr ⟨(mem_product.mp hp).1,hJ (mem_product.mp hp).2⟩
      exact mem_sdiff.mpr ⟨mem_image.mpr ⟨p,hp',rfl⟩,hno⟩
    · intro p hp q hq he
      have aux : ∀ a∈B, a∈L×ˢR := by
        intro a ha
        rcases mem_union.mp (mem_filter.mp ha).1 with ha|ha
        · exact mem_product.mpr ⟨hH (mem_product.mp ha).1,(mem_product.mp ha).2⟩
        · exact mem_product.mpr ⟨(mem_product.mp ha).1,hJ (mem_product.mp ha).2⟩
      exact hcross (aux p hp) (aux q hq) he
  have h1 := high_good_cap L R t hR hcross
  have h2 := high_good_cap R L t hL (cross_inj_swap hcross)
  change (goodGrid L R H R).card ≤
    (∑ l∈H,(tail H l).card)+2*(∑ l∈H,(tail J l).card) at h1
  change (goodGrid R L J L).card ≤
    (∑ r∈J,(tail J r).card)+2*(∑ r∈J,(tail H r).card) at h2
  rw [←goodGrid_swap L R L J] at h2
  have hs1 := sum_tail_same H
  have hs2 := sum_tail_same J
  have hsc := sum_tail_cross H J
  nlinarith

theorem cross_inter_card_le_one (L R : Finset ℕ) (hcross : CrossInj L R) :
    (L∩R).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxL,hxR⟩ := mem_inter.mp hx
  obtain ⟨hyL,hyR⟩ := mem_inter.mp hy
  have hh := hcross
    (show (x,y) ∈ L×ˢR from mem_product.mpr ⟨hxL,hyR⟩)
    (show (y,x) ∈ L×ˢR from mem_product.mpr ⟨hyL,hxR⟩)
    (by change x+y=y+x; omega)
  exact congrArg Prod.fst hh

/-- Width-independent quarter-square deficit, up to an explicit
linear boundary term. No asymptotic hypotheses or profile needed. -/
theorem bilateral_quadratic (L R : Finset ℕ) (m : ℕ) (hm : 2≤m)
    (hLc : L.card=m) (hRc : R.card=m)
    (hL : IsSidon (L : Set ℕ)) (hR : IsSidon (R : Set ℕ))
    (hcross : CrossInj L R) :
    m^2≤4*(unowned L R).card+m+14 := by
  have hmU : m≤(L∪R).card := by
    rw [←hLc]
    exact card_le_card subset_union_left
  obtain ⟨t,_,ht⟩ := exists_tail_card (L∪R) (m/2) (by omega) (by omega)
  let H := tail L t
  let J := tail R t
  have hU : H∪J=tail (L∪R) t := by
    ext x
    simp [H,J,tail,or_and_right]
  have hI : (H∩J).card≤1 := by
    apply le_trans (card_le_card ?_) (cross_inter_card_le_one L R hcross)
    intro x hx
    obtain ⟨hx1,hx2⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hx1).1,(mem_filter.mp hx2).1⟩
  have hcards := card_union_add_card_inter H J
  rw [hU,ht] at hcards
  have hcap := bilateral_rank_budget L R t hL hR hcross
  change 2*(H.card*R.card+L.card*J.card) ≤
    2*(unowned L R).card+(H.card+J.card)^2+
      4*H.card*J.card+(H.card+J.card)+4*(H∩J).card at hcap
  rw [hLc,hRc] at hcap
  -- Cast the boundary arithmetic to integers so the signed square
  -- works regardless of which side has the extra shared coordinate.
  have hc1 : (m:ℤ) - 2 ≤ 2*((H.card:ℤ)+(J.card:ℤ)) := by omega
  have hc2 : 2*((H.card:ℤ)+(J.card:ℤ)) ≤ (m:ℤ)+2 := by omega
  have hcapZ : 2*((H.card:ℤ)*(m:ℤ)+(m:ℤ)*(J.card:ℤ)) ≤
      2*((unowned L R).card:ℤ)+((H.card:ℤ)+(J.card:ℤ))^2+
      4*(H.card:ℤ)*(J.card:ℤ)+((H.card:ℤ)+(J.card:ℤ))+4*((H∩J).card:ℤ) := by
    exact_mod_cast hcap
  have hiZ : ((H∩J).card:ℤ)≤1 := by exact_mod_cast hI
  have hp := mul_nonneg (show 0≤2-((m:ℤ)-2*((H.card:ℤ)+(J.card:ℤ))) by omega)
    (show 0≤2+((m:ℤ)-2*((H.card:ℤ)+(J.card:ℤ))) by omega)
  have hfinal : (m:ℤ)^2≤4*((unowned L R).card:ℤ)+(m:ℤ)+14 := by
    nlinarith only [hcapZ,hiZ,hc2,hp,sq_nonneg ((H.card:ℤ)-(J.card:ℤ))]
  exact_mod_cast hfinal

#print axioms Erdos30.WrapRank.sum_tail_pairs
#print axioms Erdos30.WrapRank.sum_tail_cross
#print axioms Erdos30.WrapRank.sum_tail_same
#print axioms Erdos30.WrapRank.nested_tail
#print axioms Erdos30.WrapRank.goodGrid_swap
#print axioms Erdos30.WrapRank.high_good_cap
#print axioms Erdos30.WrapRank.bilateral_rank_budget
#print axioms Erdos30.WrapRank.cross_inter_card_le_one
#print axioms Erdos30.WrapRank.bilateral_quadratic


/-! ## Actual interval transport and the owner bill. -/

def leftOffsets (X : Finset ℕ) (a : ℕ) : Finset ℕ :=
  X.image (fun x=>x-a)

def rightOffsets (Y : Finset ℕ) (b : ℕ) : Finset ℕ :=
  Y.image (fun y=>b-y)

theorem leftOffsets_card (X : Finset ℕ) (a : ℕ)
    (ha : ∀ x∈X, a≤x) :
    (leftOffsets X a).card=X.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  have h1 := ha x hx
  have h2 := ha y hy
  change x-a=y-a at h
  omega

theorem rightOffsets_card (Y : Finset ℕ) (b : ℕ)
    (hb : ∀ y∈Y, y≤b) :
    (rightOffsets Y b).card=Y.card := by
  apply card_image_of_injOn
  intro x hx y hy h
  have h1 := hb x hx
  have h2 := hb y hy
  change b-x=b-y at h
  omega

theorem leftOffsets_sidon {A X : Finset ℕ} (a : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hX : X⊆A) (ha : ∀ x∈X, a≤x) :
    IsSidon (leftOffsets X a : Set ℕ) := by
  intro i hi j hj u hu v hv he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  have h1 := ha x hx
  have h2 := ha y hy
  have h3 := ha z hz
  have h4 := ha w hw
  have hsum : x+z=y+w := by omega
  rcases hS x (hX hx) y (hX hy) z (hX hz) w (hX hw) hsum with h|h
  · exact Or.inl ⟨by rw [h.1],by rw [h.2]⟩
  · exact Or.inr ⟨by rw [h.1],by rw [h.2]⟩

theorem rightOffsets_sidon {A Y : Finset ℕ} (b : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hY : Y⊆A) (hb : ∀ y∈Y, y≤b) :
    IsSidon (rightOffsets Y b : Set ℕ) := by
  intro i hi j hj u hu v hv he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hu
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  have h1 := hb x hx
  have h2 := hb y hy
  have h3 := hb z hz
  have h4 := hb w hw
  have hsum : x+z=y+w := by omega
  rcases hS x (hY hx) y (hY hy) z (hY hz) w (hY hw) hsum with h|h
  · exact Or.inl ⟨by rw [h.1],by rw [h.2]⟩
  · exact Or.inr ⟨by rw [h.1],by rw [h.2]⟩

theorem offsets_cross_inj {A X Y : Finset ℕ} (a b : ℕ)
    (hS : IsSidon (A : Set ℕ)) (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X, a≤x) (hb : ∀ y∈Y, y≤b)
    (hsep : ∀ x∈X, ∀ y∈Y, x<y) :
    CrossInj (leftOffsets X a) (rightOffsets Y b) := by
  rintro ⟨l,r⟩ hp ⟨l',r'⟩ hq he
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  obtain ⟨hl',hr'⟩ := mem_product.mp hq
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hr'
  have h1 := ha x hx
  have h2 := hb y hy
  have h3 := ha u hu
  have h4 := hb v hv
  change x-a+(b-y)=u-a+(b-v) at he
  have hs : x+v=u+y := by omega
  rcases hS x (hX hx) u (hX hu) v (hY hv) y (hY hy) hs with hh|hh
  · exact Prod.ext (by rw [hh.1]) (by rw [hh.2])
  · have hh' := hsep x hx y hy
    omega

theorem mem_posDiffs_iff {A : Finset ℕ} {d : ℕ} :
    d∈posDiffs A ↔ ∃ x∈A,∃ y∈A,x<y∧x+d=y := by
  constructor
  · exact diff_owner
  · rintro ⟨x,hx,y,hy,hxy,he⟩
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hxy⟩,by omega⟩

theorem leftOffsets_diffs (X : Finset ℕ) (a : ℕ)
    (ha : ∀ x∈X,a≤x) : posDiffs (leftOffsets X a)=posDiffs X := by
  ext d
  simp only [mem_posDiffs_iff]
  constructor
  · rintro ⟨u,hu,v,hv,hlt,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have h1 := ha x hx
    have h2 := ha y hy
    exact ⟨x,hx,y,hy,by omega,by omega⟩
  · rintro ⟨x,hx,y,hy,hlt,he⟩
    have h1 := ha x hx
    have h2 := ha y hy
    exact ⟨x-a,mem_image_of_mem _ hx,y-a,mem_image_of_mem _ hy,by omega,by omega⟩

theorem rightOffsets_diffs (Y : Finset ℕ) (b : ℕ)
    (hb : ∀ y∈Y,y≤b) : posDiffs (rightOffsets Y b)=posDiffs Y := by
  ext d
  simp only [mem_posDiffs_iff]
  constructor
  · rintro ⟨u,hu,v,hv,hlt,he⟩
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    have h1 := hb x hx
    have h2 := hb y hy
    exact ⟨y,hy,x,hx,by omega,by omega⟩
  · rintro ⟨x,hx,y,hy,hlt,he⟩
    have h1 := hb x hx
    have h2 := hb y hy
    exact ⟨b-y,mem_image_of_mem _ hy,b-x,mem_image_of_mem _ hx,by omega,by omega⟩

def earlyMissing (A : Finset ℕ) (H : ℕ) : Finset ℕ :=
  Icc 1 H \ posDiffs A

/-- Realized unowned wrapped slots; each has an ambient owner
outside the two internal endpoint families. -/
def externalOwned (A L R : Finset ℕ) : Finset ℕ :=
  unowned L R ∩ posDiffs A

theorem unowned_budget (A L R : Finset ℕ) (H : ℕ)
    (hw : cross L R⊆Icc 0 H) :
    (unowned L R).card≤1+(earlyMissing A H).card+(externalOwned A L R).card := by
  have hsub : unowned L R⊆insert 0 (earlyMissing A H∪externalOwned A L R) := by
    intro d hd
    have hdc := (mem_sdiff.mp hd).1
    by_cases h0 : d=0
    · exact mem_insert.mpr (Or.inl h0)
    · apply mem_insert.mpr
      right
      by_cases hp : d∈posDiffs A
      · exact mem_union_right _ (mem_inter.mpr ⟨hd,hp⟩)
      · apply mem_union_left
        exact mem_sdiff.mpr ⟨mem_Icc.mpr ⟨by omega,(mem_Icc.mp (hw hdc)).2⟩,hp⟩
  have h1 := card_le_card hsub
  have h2 := card_insert_le 0 (earlyMissing A H∪externalOwned A L R)
  have h3 := card_union_le (earlyMissing A H) (externalOwned A L R)
  omega

/-- A concrete actual owner certificate. The realized slot cannot
have both endpoints in either endpoint cluster. -/
theorem external_owner_actual {A X Y : Finset ℕ} (a b : ℕ)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b)
    {d : ℕ}
    (hd : d∈externalOwned A (leftOffsets X a) (rightOffsets Y b)) :
    ∃ x∈A,∃ y∈A,x<y∧x+d=y∧
      ¬(x∈X∧y∈X)∧¬(x∈Y∧y∈Y) := by
  obtain ⟨hu,hdA⟩ := mem_inter.mp hd
  have hn := (mem_sdiff.mp hu).2
  rw [leftOffsets_diffs X a ha,rightOffsets_diffs Y b hb] at hn
  obtain ⟨x,hx,y,hy,hxy,he⟩ := diff_owner hdA
  refine ⟨x,hx,y,hy,hxy,he,?_,?_⟩
  · rintro ⟨hxX,hyX⟩
    exact hn (mem_union_left _ (mem_posDiffs_iff.mpr ⟨x,hxX,y,hyX,hxy,he⟩))
  · rintro ⟨hxY,hyY⟩
    exact hn (mem_union_right _ (mem_posDiffs_iff.mpr ⟨x,hxY,y,hyY,hxy,he⟩))

/-- The width-independent rank theorem now acts on one actual
integer Sidon set, with both endpoint offsets, and a single short
difference window. -/
theorem actual_bilateral_bill (A X Y : Finset ℕ) (a b H m : ℕ)
    (hm : 2≤m) (hXc : X.card=m) (hYc : Y.card=m)
    (hS : IsSidon (A : Set ℕ)) (hX : X⊆A) (hY : Y⊆A)
    (ha : ∀ x∈X,a≤x) (hb : ∀ y∈Y,y≤b)
    (hsep : ∀ x∈X,∀ y∈Y,x<y)
    (hwidth : ∀ x∈X,∀ y∈Y,x-a+(b-y)≤H) :
    m^2≤4*((earlyMissing A H).card+
      (externalOwned A (leftOffsets X a) (rightOffsets Y b)).card)+m+18 := by
  let L := leftOffsets X a
  let R := rightOffsets Y b
  have hLc : L.card=m := (leftOffsets_card X a ha).trans hXc
  have hRc : R.card=m := (rightOffsets_card Y b hb).trans hYc
  have hcap := bilateral_quadratic L R m hm hLc hRc
    (leftOffsets_sidon a hS hX ha) (rightOffsets_sidon b hS hY hb)
    (offsets_cross_inj a b hS hX hY ha hb hsep)
  have hW : cross L R⊆Icc 0 H := by
    intro d hd
    obtain ⟨⟨l,r⟩,hp,rfl⟩ := mem_image.mp hd
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hr
    exact mem_Icc.mpr ⟨Nat.zero_le _,hwidth x hx y hy⟩
  have hbgt := unowned_budget A L R H hW
  change m^2≤4*((earlyMissing A H).card+(externalOwned A L R).card)+m+18
  omega

#print axioms Erdos30.WrapRank.leftOffsets_card
#print axioms Erdos30.WrapRank.rightOffsets_card
#print axioms Erdos30.WrapRank.leftOffsets_sidon
#print axioms Erdos30.WrapRank.rightOffsets_sidon
#print axioms Erdos30.WrapRank.offsets_cross_inj
#print axioms Erdos30.WrapRank.mem_posDiffs_iff
#print axioms Erdos30.WrapRank.leftOffsets_diffs
#print axioms Erdos30.WrapRank.rightOffsets_diffs
#print axioms Erdos30.WrapRank.unowned_budget
#print axioms Erdos30.WrapRank.external_owner_actual
#print axioms Erdos30.WrapRank.actual_bilateral_bill

end Erdos30.WrapRank
