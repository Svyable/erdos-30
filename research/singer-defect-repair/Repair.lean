import Erdos30
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Defect-tolerant repair of integer Sidon sets

Choose one representative edge of each realized lag class. Delete the
first endpoint of every other edge. This simultaneously repairs ALL
collisions, with cost at most (#edges - #realized labels). An arbitrary
window can be removed in the same budget. The terminal result uses
the repository's actual h, not a substitute extremal function.
-/

namespace Erdos30.DefectRepair

def edges (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter (fun e => e.1 < e.2)

def lag (e : ℕ × ℕ) : ℕ := e.2-e.1

def excess (A : Finset ℕ) (color : ℕ × ℕ → ℕ) : ℕ :=
  (edges A).card - ((edges A).image color).card

theorem mem_edges {A : Finset ℕ} {e : ℕ × ℕ} :
    e ∈ edges A ↔ e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 < e.2 := by
  simp [edges, and_assoc]

theorem edges_mono {A B : Finset ℕ} (h : A ⊆ B) : edges A ⊆ edges B := by
  intro e he
  obtain ⟨h1,h2,hlt⟩ := mem_edges.mp he
  exact mem_edges.mpr ⟨h h1,h h2,hlt⟩

/-- One deletion per surplus edge suffices. This is a simultaneous
repair, rather than paying separately for each pairwise collision.
The optional forbidden set W is deleted at the same time. -/
theorem repair_labels (A W : Finset ℕ) (color : ℕ × ℕ → ℕ) :
    ∃ B : Finset ℕ, B ⊆ A \ W ∧
      Set.InjOn color (edges B : Set (ℕ × ℕ)) ∧
      A.card ≤ B.card + (A ∩ W).card + excess A color := by
  classical
  let P := edges A
  let D := P.image color
  have hsurj : Set.SurjOn color (P : Set (ℕ × ℕ)) (D : Set ℕ) := by
    intro c hc
    exact Finset.mem_image.mp hc
  obtain ⟨R,hR,hInj,hImage⟩ :=
    Finset.exists_subset_injOn_image_eq_of_surjOn (P : Set (ℕ × ℕ)) D hsurj
  have hRP : R ⊆ P := by
    intro e he
    exact hR he
  have hcardR : R.card = D.card := by
    rw [← hImage, Finset.card_image_of_injOn hInj]
  let Q := (P \ R).image Prod.fst
  have hQ : Q.card ≤ excess A color := by
    unfold Q excess
    have h := Finset.card_image_le (s := P \ R) (f := Prod.fst)
    rw [Finset.card_sdiff_of_subset hRP, hcardR] at h
    exact h
  let B := (A \ W) \ Q
  have hBW : B ⊆ A \ W := Finset.sdiff_subset
  have hBA : B ⊆ A := hBW.trans Finset.sdiff_subset
  have hgood : edges B ⊆ R := by
    intro e he
    have heP : e ∈ P := edges_mono hBA he
    by_contra hnot
    have hebad : e ∈ P \ R := Finset.mem_sdiff.mpr ⟨heP,hnot⟩
    have hfst : e.1 ∈ Q := Finset.mem_image.mpr ⟨e,hebad,rfl⟩
    have hfstB := (mem_edges.mp he).1
    exact (Finset.mem_sdiff.mp hfstB).2 hfst
  have hcardW : A.card = (A \ W).card + (A ∩ W).card := by
    rw [Finset.card_sdiff, Finset.inter_comm W A]
    have hle : (A ∩ W).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hcardB : (A \ W).card ≤ B.card + Q.card :=
    Finset.card_le_card_sdiff_add_card
  refine ⟨B,hBW,?_,by omega⟩
  intro e he f hf hEq
  exact hInj (hgood he) (hgood hf) hEq

/-- Positive difference injectivity implies the genuine unordered-sum
Sidon predicate, including repeated summands. -/
theorem sidon_of_lag_injective (B : Finset ℕ)
    (h : Set.InjOn lag (edges B : Set (ℕ × ℕ))) :
    IsSidon (B : Set ℕ) := by
  intro a ha b hb c hc d hd hs
  rcases lt_trichotomy a b with hab | hab | hab
  · have hdc : d<c := by omega
    have he : (a,b) ∈ edges B := mem_edges.mpr ⟨ha,hb,hab⟩
    have hf : (d,c) ∈ edges B := mem_edges.mpr ⟨hd,hc,hdc⟩
    have hEq : lag (a,b) = lag (d,c) := by unfold lag; simp only; omega
    have hh := h he hf hEq
    exact Or.inr ⟨congrArg Prod.fst hh, (congrArg Prod.snd hh).symm⟩
  · exact Or.inl ⟨hab,by omega⟩
  · have hcd : c<d := by omega
    have he : (b,a) ∈ edges B := mem_edges.mpr ⟨hb,ha,hab⟩
    have hf : (c,d) ∈ edges B := mem_edges.mpr ⟨hc,hd,hcd⟩
    have hEq : lag (b,a) = lag (c,d) := by unfold lag; simp only; omega
    have hh := h he hf hEq
    exact Or.inr ⟨congrArg Prod.snd hh,(congrArg Prod.fst hh).symm⟩

/-- An arbitrary coloring that is a function of ordinary positive lag
may be stricter than ordinary difference uniqueness. -/
theorem repair_sidon (A W : Finset ℕ) (color : ℕ → ℕ) :
    ∃ B : Finset ℕ, B ⊆ A \ W ∧ IsSidon (B : Set ℕ) ∧
      A.card ≤ B.card + (A ∩ W).card + excess A (fun e => color (lag e)) := by
  obtain ⟨B,hB,hinj,hcard⟩ := repair_labels A W (fun e => color (lag e))
  refine ⟨B,hB,sidon_of_lag_injective B ?_,hcard⟩
  intro e he f hf heq
  exact hinj he hf (congrArg color heq)

/-- A finite set after removing a window and repairing repeated labels
contributes directly to the repository's extremal function. -/
theorem repair_bound_h (A W : Finset ℕ) (color : ℕ → ℕ) (N : ℕ)
    (hsub : A \ W ⊆ Finset.Icc 1 N) :
    A.card ≤ h N + (A ∩ W).card + excess A (fun e => color (lag e)) := by
  obtain ⟨B,hB,hSid,hcard⟩ := repair_sidon A W color
  have hBN : B ⊆ Finset.Icc 1 N := hB.trans hsub
  have hle : B.card ≤ h N := by
    by_cases hpos : 0 < B.card
    · exact (Finset.le_maxSidonSubsetCard_iff B.card hpos (Finset.Icc 1 N)).mpr
        ⟨B,hBN,rfl,hSid⟩
    · omega
  omega

/-- Exact margin amplifier with a nonzero repair loss.
If N <= k² - 2k(C+loss), then the repaired cardinality gives margin C.
All quantities are actual integer interval endpoints and real sqrt. -/
theorem robust_margin (N k loss C : ℕ)
    (hcard : k ≤ h N + loss)
    (hroom : C+loss ≤ k)
    (hwidth : (N : ℝ) ≤ (k : ℝ)^2-2*(k : ℝ)*((C : ℝ)+(loss : ℝ))) :
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  have hk : (k : ℝ) ≤ (h N : ℝ)+(loss : ℝ) := by exact_mod_cast hcard
  have hr : (C : ℝ)+(loss : ℝ) ≤ (k : ℝ) := by exact_mod_cast hroom
  have hs : Real.sqrt (N : ℝ) ≤ (k : ℝ)-((C : ℝ)+(loss : ℝ)) := by
    apply (Real.sqrt_le_iff).2
    constructor
    · linarith
    · nlinarith [sq_nonneg ((C : ℝ)+(loss : ℝ))]
  linarith

/-- Trimming an actual suffix of length L and repairing repeated
labels yields a certified margin in the canonical h(N).
There is NO assumption that the removed window is empty or that
the initial set is modular Sidon. -/
theorem trim_repair_credit (q L C : ℕ) (A : Finset ℕ)
    (color : ℕ → ℕ)
    (hA : A ⊆ Finset.Icc 1 (q^2+q+1))
    (hk : A.card=q+1)
    (hL : L ≤ q^2+q+1) :
    let N := q^2+q+1-L
    let W := Finset.Ioc N (q^2+q+1)
    let loss := (A ∩ W).card + excess A (fun e => color (lag e))
    C+loss ≤ q+1 →
    2*(q+1)*(C+loss) ≤ q+L →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  dsimp only
  let N := q^2+q+1-L
  let W := Finset.Ioc N (q^2+q+1)
  let loss := (A ∩ W).card + excess A (fun e => color (lag e))
  change C+loss ≤ q+1 → 2*(q+1)*(C+loss) ≤ q+L →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ)
  intro hroom hcredit
  have hsub : A \ W ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨hxA,hxW⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hA hxA)
    refine Finset.mem_Icc.mpr ⟨hlo,?_⟩
    by_contra hn
    exact hxW (Finset.mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hcard : q+1 ≤ h N + loss := by
    have hh := repair_bound_h A W color N hsub
    rw [hk] at hh
    unfold loss
    omega
  apply robust_margin N (q+1) loss C hcard hroom
  have hcreditR : (2 : ℝ)*((q : ℝ)+1)*((C : ℝ)+(loss : ℝ)) ≤
      (q : ℝ)+(L : ℝ) := by exact_mod_cast hcredit
  have hNR : (N : ℝ)=(q : ℝ)^2+(q : ℝ)+1-(L : ℝ) := by
    unfold N
    rw [Nat.cast_sub hL]
    push_cast
    ring
  rw [hNR]
  push_cast
  nlinarith

/-- Optional modular unoriented lag color, suitable for cyclic energy. -/
def cyclicColor (M d : ℕ) : ℕ := min d (M-d)

#print axioms Erdos30.DefectRepair.trim_repair_credit

#print axioms Erdos30.DefectRepair.mem_edges
#print axioms Erdos30.DefectRepair.edges_mono
#print axioms Erdos30.DefectRepair.repair_labels
#print axioms Erdos30.DefectRepair.sidon_of_lag_injective
#print axioms Erdos30.DefectRepair.repair_sidon
#print axioms Erdos30.DefectRepair.repair_bound_h
#print axioms Erdos30.DefectRepair.robust_margin

/-- The number of actual edges of a given label. -/
def multiplicity (P : Finset (ℕ × ℕ)) (color : ℕ × ℕ → ℕ) (j : ℕ) : ℕ :=
  (P.filter (fun e => color e=j)).card

/-- Exact surplus count: one per nonrepresentative edge. -/
theorem surplus_eq_sum (P : Finset (ℕ × ℕ)) (color : ℕ × ℕ → ℕ) :
    P.card-(P.image color).card =
      ∑ j ∈ P.image color, (multiplicity P color j-1) := by
  classical
  have hpos : ∀ j ∈ P.image color, 1 ≤ multiplicity P color j := by
    intro j hj
    obtain ⟨e,he,hEq⟩ := Finset.mem_image.mp hj
    exact Finset.card_pos.mpr ⟨e,Finset.mem_filter.mpr ⟨he,hEq⟩⟩
  have hsum : P.card = ∑ j ∈ P.image color, multiplicity P color j :=
    Finset.card_eq_sum_card_image color P
  have hsplit : (∑ j ∈ P.image color, (multiplicity P color j-1)) +
      (P.image color).card = ∑ j ∈ P.image color, multiplicity P color j := by
    calc
      _ = ∑ j ∈ P.image color, ((multiplicity P color j-1)+1) := by
        rw [Finset.sum_add_distrib]
        simp
      _ = _ := Finset.sum_congr rfl (fun j hj => Nat.sub_add_cancel (hpos j hj))
  omega

/-- The oriented collision energy of a histogram, counted twice.
For cyclic unoriented distance classes at odd M and k(k-1)=M-1,
this is exactly the correlation-energy surplus over 2k²-k.
That cyclic identification is proved in the written note. -/
def labelEnergy (A : Finset ℕ) (color : ℕ × ℕ → ℕ) : ℕ :=
  2*(∑ j ∈ (edges A).image color,
    multiplicity (edges A) color j*(multiplicity (edges A) color j-1))

/-- Four units of oriented energy pay for one surplus edge. -/
theorem four_excess_le_labelEnergy (A : Finset ℕ) (color : ℕ × ℕ → ℕ) :
    4*excess A color ≤ labelEnergy A color := by
  classical
  unfold excess labelEnergy
  rw [surplus_eq_sum]
  have hle : 2*(∑ j ∈ (edges A).image color,
        (multiplicity (edges A) color j-1)) ≤
      ∑ j ∈ (edges A).image color,
        multiplicity (edges A) color j*(multiplicity (edges A) color j-1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    let m := multiplicity (edges A) color j
    change 2*(m-1) ≤ m*(m-1)
    by_cases hm : 2 ≤ m
    · exact Nat.mul_le_mul_right _ hm
    · have hzero : m-1=0 := by omega
      simp [hzero]
  omega

/-- The same construction with a quadratic energy budget instead of
an exact duplicate count. This is an unconditional implication for
actual finite marks; existence of a winning family is not assumed. -/
theorem trim_energy_credit (q L C : ℕ) (A : Finset ℕ)
    (color : ℕ → ℕ)
    (hA : A ⊆ Finset.Icc 1 (q^2+q+1))
    (hk : A.card=q+1) (hL : L ≤ q^2+q+1) :
    let N := q^2+q+1-L
    let W := Finset.Ioc N (q^2+q+1)
    let loss := (A ∩ W).card + labelEnergy A (fun e => color (lag e))/4
    C+loss ≤ q+1 →
    2*(q+1)*(C+loss) ≤ q+L →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  dsimp only
  intro hroom hcredit
  have hfour := four_excess_le_labelEnergy A (fun e => color (lag e))
  have hsmall : excess A (fun e => color (lag e)) ≤
      labelEnergy A (fun e => color (lag e))/4 := by omega
  have hle :
      C+((A ∩ Finset.Ioc (q^2+q+1-L) (q^2+q+1)).card +
        excess A (fun e => color (lag e))) ≤
      C+((A ∩ Finset.Ioc (q^2+q+1-L) (q^2+q+1)).card +
        labelEnergy A (fun e => color (lag e))/4) := by omega
  exact trim_repair_credit q L C A color hA hk hL
    (hle.trans hroom) ((Nat.mul_le_mul_left _ hle).trans hcredit)

#print axioms Erdos30.DefectRepair.surplus_eq_sum
#print axioms Erdos30.DefectRepair.four_excess_le_labelEnergy
#print axioms Erdos30.DefectRepair.trim_energy_credit

/-- Localized repair: collisions involving deleted window marks are
not charged a second time. -/
theorem repair_bound_h_after_trim (A W : Finset ℕ) (color : ℕ → ℕ) (N : ℕ)
    (hsub : A \ W ⊆ Finset.Icc 1 N) :
    A.card ≤ h N + (A ∩ W).card +
      excess (A \ W) (fun e => color (lag e)) := by
  have hh := repair_bound_h (A \ W) ∅ color N (by simpa using hsub)
  simp only [Finset.inter_empty, Finset.card_empty, add_zero] at hh
  have hsplit : A.card = (A \ W).card + (A ∩ W).card := by
    rw [Finset.card_sdiff, Finset.inter_comm W A]
    have hle : (A ∩ W).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    omega
  omega

/-- Exact localized energy-credit criterion, with no global collision
budget and no perfect-difference assumption. -/
theorem trim_local_energy_credit (q L C : ℕ) (A : Finset ℕ)
    (color : ℕ → ℕ)
    (hA : A ⊆ Finset.Icc 1 (q^2+q+1))
    (hk : A.card=q+1) (hL : L ≤ q^2+q+1) :
    let N := q^2+q+1-L
    let W := Finset.Ioc N (q^2+q+1)
    let loss := (A ∩ W).card + labelEnergy (A \ W) (fun e => color (lag e))/4
    C+loss ≤ q+1 →
    2*(q+1)*(C+loss) ≤ q+L →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  dsimp only
  let N := q^2+q+1-L
  let W := Finset.Ioc N (q^2+q+1)
  let loss := (A ∩ W).card + labelEnergy (A \ W) (fun e => color (lag e))/4
  change C+loss ≤ q+1 → 2*(q+1)*(C+loss) ≤ q+L →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ)
  intro hroom hcredit
  have hsub : A \ W ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨hxA,hxW⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp (hA hxA)
    refine Finset.mem_Icc.mpr ⟨hlo,?_⟩
    by_contra hn
    exact hxW (Finset.mem_Ioc.mpr ⟨by omega,hhi⟩)
  have hfour := four_excess_le_labelEnergy (A \ W) (fun e => color (lag e))
  have hsmall : excess (A \ W) (fun e => color (lag e)) ≤
      labelEnergy (A \ W) (fun e => color (lag e))/4 := by omega
  have hcard : q+1 ≤ h N + loss := by
    have hh := repair_bound_h_after_trim A W color N hsub
    rw [hk] at hh
    unfold loss
    omega
  apply robust_margin N (q+1) loss C hcard hroom
  have hcreditR : (2 : ℝ)*((q : ℝ)+1)*((C : ℝ)+(loss : ℝ)) ≤
      (q : ℝ)+(L : ℝ) := by exact_mod_cast hcredit
  have hNR : (N : ℝ)=(q : ℝ)^2+(q : ℝ)+1-(L : ℝ) := by
    unfold N
    rw [Nat.cast_sub hL]
    push_cast
    ring
  rw [hNR]
  push_cast
  nlinarith

#print axioms Erdos30.DefectRepair.repair_bound_h_after_trim
#print axioms Erdos30.DefectRepair.trim_local_energy_credit

/-- Sharp squared endpoint criterion; unlike the linear sufficient
credit bound, this retains the positive square of the repair cost. -/
theorem robust_margin_exact (N k loss C : ℕ)
    (hcard : k ≤ h N + loss)
    (hroom : C+loss ≤ k)
    (hwidth : N ≤ (k-(C+loss))^2) :
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  have hk : (k : ℝ) ≤ (h N : ℝ)+(loss : ℝ) := by exact_mod_cast hcard
  have hr : (C : ℝ)+(loss : ℝ) ≤ (k : ℝ) := by exact_mod_cast hroom
  have hwidthR : (N : ℝ) ≤ ((k-(C+loss) : ℕ) : ℝ)^2 := by exact_mod_cast hwidth
  rw [Nat.cast_sub hroom, Nat.cast_add] at hwidthR
  have hs : Real.sqrt (N : ℝ) ≤ (k : ℝ)-((C : ℝ)+(loss : ℝ)) := by
    exact (Real.sqrt_le_iff).mpr ⟨by linarith,hwidthR⟩
  linarith

/-- Sharp endpoint test with collision energy measured ONLY on the
retained marks, directly targeting the actual extremal function. -/
theorem local_energy_margin_exact (A W : Finset ℕ) (color : ℕ → ℕ)
    (N C : ℕ) (hsub : A \ W ⊆ Finset.Icc 1 N) :
    let loss := (A ∩ W).card + labelEnergy (A \ W) (fun e => color (lag e))/4
    C+loss ≤ A.card →
    N ≤ (A.card-(C+loss))^2 →
    (C : ℝ) ≤ (h N : ℝ)-Real.sqrt (N : ℝ) := by
  dsimp only
  intro hroom hwidth
  have hh := repair_bound_h_after_trim A W color N hsub
  have hfour := four_excess_le_labelEnergy (A \ W) (fun e => color (lag e))
  have hsmall : excess (A \ W) (fun e => color (lag e)) ≤
      labelEnergy (A \ W) (fun e => color (lag e))/4 := by omega
  apply robust_margin_exact N A.card
    ((A ∩ W).card + labelEnergy (A \ W) (fun e => color (lag e))/4) C
    (by omega) hroom hwidth

#print axioms Erdos30.DefectRepair.robust_margin_exact
#print axioms Erdos30.DefectRepair.local_energy_margin_exact

end Erdos30.DefectRepair
