import ReflectedCompression

open Finset
open scoped BigOperators

namespace ReflectedRepair

/-- Tail-first greedy assignment: each form is charged only to its
first nonzero coordinate, i.e. the last coordinate assigned. -/
noncomputable def firstBucket {n : ℕ} (F : Finset (Fin n → ℤ)) (i : Fin n) : Finset (Fin n → ℤ) := by
  classical
  exact F.filter (fun a => a i≠0 ∧ ∀ j : Fin n, j < i → a j=0)

theorem firstBucket_tail_card {n : ℕ} (F : Finset (Fin (n+1) → ℤ)) (j : Fin n) :
    (firstBucket ((F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)) j).card ≤
      (firstBucket F j.succ).card := by
  classical
  let G : Finset (Fin n → ℤ) := (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
  have hsub : firstBucket G j ⊆ (firstBucket F j.succ).image (fun a i=>a i.succ) := by
    intro a ha
    unfold firstBucket at ha
    obtain ⟨haG,hanon,haz⟩ := Finset.mem_filter.mp ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp haG
    obtain ⟨hbF,hb0⟩ := Finset.mem_filter.mp hb
    apply Finset.mem_image.mpr
    refine ⟨b,Finset.mem_filter.mpr ⟨hbF,hanon,?_⟩,rfl⟩
    intro k hk
    revert hk
    refine Fin.cases ?_ (fun l => ?_) k
    · intro _
      exact hb0
    · intro hl
      exact haz l (by simpa using hl)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The coordinate height depends on the largest individual bucket,
rather than on the total number of nonzero forms. -/
theorem bounded_bucket_avoidance {n : ℕ} (F : Finset (Fin n → ℤ))
    (hF : ∀ a∈F,a≠0) (B : ℕ) (hB : ∀ i,(firstBucket F i).card<B) :
    ∃ w : Fin n → ℤ, (∀ i,1≤w i ∧ w i≤(B:ℤ)) ∧
      ∀ a∈F,(∑ i,a i*w i)≠0 := by
  classical
  induction n with
  | zero =>
    refine ⟨fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,?_⟩
    intro a ha
    exact (hF a ha (funext (fun i=>Fin.elim0 i))).elim
  | succ n ih =>
    let G : Finset (Fin n → ℤ) :=
      (F.filter (fun a=>a 0=0)).image (fun a i=>a i.succ)
    have hGn : ∀ a∈G,a≠0 := by
      intro a ha hz
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
      have hb' := Finset.mem_filter.mp hb
      apply hF b hb'.1
      funext i
      refine Fin.cases hb'.2 (fun j=>?_ ) i
      exact congrFun hz j
    have hGc (i : Fin n) : (firstBucket G i).card<B :=
      (firstBucket_tail_card F i).trans_lt (hB i.succ)
    obtain ⟨w,hw,hwa⟩ := ih G hGn hGc
    let F0 := F.filter (fun a=>a 0≠0)
    have hF0 : F0 = firstBucket F 0 := by
      ext a
      simp [F0,firstBucket]
    have hF0c : F0.card<B := by rw [hF0]; exact hB 0
    have hex : ∃ t : Fin B, ∀ a∈F0,
        a 0*((t.val:ℤ)+1)+(∑ i : Fin n,a i.succ*w i)≠0 := by
      by_contra h
      push Not at h
      let f (t : Fin B) := Classical.choose (h t)
      have hf (t : Fin B) := Classical.choose_spec (h t)
      have hle : (Finset.univ : Finset (Fin B)).card≤F0.card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t _
          exact (hf t).1
        · intro t _ s _ he
          have ht := (hf t).2
          have hs := (hf s).2
          change f t 0*((t.val:ℤ)+1)+(∑ i : Fin n,f t i.succ*w i)=0 at ht
          change f s 0*((s.val:ℤ)+1)+(∑ i : Fin n,f s i.succ*w i)=0 at hs
          rw [←he] at hs
          have hm : f t 0*((t.val:ℤ)+1)=f t 0*((s.val:ℤ)+1) := by linarith
          have hn : f t 0≠0 := (Finset.mem_filter.mp (hf t).1).2
          have hts := mul_left_cancel₀ hn hm
          apply Fin.ext
          omega
      simp at hle
      omega
    obtain ⟨t,ht⟩ := hex
    refine ⟨Fin.cons ((t.val:ℤ)+1) w,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j=>?_ ) i
      · simp only [Fin.cons_zero]
        have := t.isLt
        omega
      · simpa only [Fin.cons_succ] using hw j
    · intro a ha
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
      by_cases h0 : a 0=0
      · rw [h0,zero_mul,zero_add]
        exact hwa _ (Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,h0⟩,rfl⟩)
      · exact ht a (Finset.mem_filter.mpr ⟨ha,h0⟩)

/-- Absolute value of the projection is controlled by the actual L1
size of the mark, not the ambient dimension. -/
theorem project_abs_le_l1 {n : ℕ} (w v : Fin n → ℤ) (B : ℤ)
    (hw : ∀ i,1≤w i ∧ w i≤B) :
    |project w v|≤B*(∑ i,|v i|) := by
  unfold project
  calc
    _ ≤ ∑ i, |v i*w i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,B*|v i| := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul,abs_of_nonneg (show 0≤w i by have := (hw i).1; omega),mul_comm (|v i|)]
      exact mul_le_mul_of_nonneg_right (hw i).2 (abs_nonneg _)
    _ = _ := by rw [Finset.mul_sum]

end ReflectedRepair

#print axioms ReflectedRepair.firstBucket_tail_card
#print axioms ReflectedRepair.bounded_bucket_avoidance
#print axioms ReflectedRepair.project_abs_le_l1


namespace ReflectedRepair

/-- The set of nonzero linear forms corresponding to distinct signed
pair sums. -/
noncomputable def collisionForms {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) : Finset (Fin n → ℤ) := by
  classical
  exact ((Finset.univ : Finset (SignedQuad κ)).image (collisionForm v)).filter (fun a=>a≠0)

def activeLetters {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (i : Fin n) : Finset (Bool×κ) :=
  Finset.univ.filter (fun a => signedMark (fun x=>v x i) a≠0)

/-- Cubic counting of possible forms with a given nonzero coordinate:
some one of their four letters must be active at that coordinate. -/
theorem collision_bucket_card_le {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (i : Fin n) :
    (firstBucket (collisionForms v) i).card ≤
      4*(activeLetters v i).card*(2*Fintype.card κ)^3 := by
  classical
  let E := activeLetters v i
  let U : Finset (Bool×κ) := univ
  let T1 := E ×ˢ U ×ˢ U ×ˢ U
  let T2 := U ×ˢ E ×ˢ U ×ˢ U
  let T3 := U ×ˢ U ×ˢ E ×ˢ U
  let T4 := U ×ˢ U ×ˢ U ×ˢ E
  let T := T1 ∪ T2 ∪ T3 ∪ T4
  have hsub : firstBucket (collisionForms v) i ⊆ T.image (collisionForm v) := by
    intro a ha
    unfold firstBucket at ha
    obtain ⟨haF,hane,_⟩ := Finset.mem_filter.mp ha
    obtain ⟨ham,_⟩ := Finset.mem_filter.mp haF
    obtain ⟨p,_,he⟩ := Finset.mem_image.mp ham
    apply Finset.mem_image.mpr
    refine ⟨p,?_,he⟩
    by_cases h1 : p.1∈E
    · simp [T,T1,U,h1]
    by_cases h2 : p.2.1∈E
    · simp [T,T2,U,h2]
    by_cases h3 : p.2.2.1∈E
    · simp [T,T3,U,h3]
    by_cases h4 : p.2.2.2∈E
    · simp [T,T4,U,h4]
    exfalso
    apply hane
    rw [←he]
    have e1 : signedMark (fun x=>v x i) p.1=0 := by simpa [E,activeLetters] using h1
    have e2 : signedMark (fun x=>v x i) p.2.1=0 := by simpa [E,activeLetters] using h2
    have e3 : signedMark (fun x=>v x i) p.2.2.1=0 := by simpa [E,activeLetters] using h3
    have e4 : signedMark (fun x=>v x i) p.2.2.2=0 := by simpa [E,activeLetters] using h4
    simp [collisionForm,e1,e2,e3,e4]
  have hT : T.card≤T1.card+T2.card+T3.card+T4.card := by
    have h1 := Finset.card_union_le T1 T2
    have h2 := Finset.card_union_le (T1∪T2) T3
    have h3 := Finset.card_union_le (T1∪T2∪T3) T4
    change (T1∪T2∪T3∪T4).card≤_
    omega
  calc
    _ ≤ (T.image (collisionForm v)).card := Finset.card_le_card hsub
    _ ≤ T.card := Finset.card_image_le
    _ ≤ _ := hT
    _ = _ := by simp [T1,T2,T3,T4,U,E,Finset.card_product,Fintype.card_prod,pow_succ]; ring

/-- If each column has at most C active signed letters, the generic
greedy embedding needs only cubic coordinate weights. -/
theorem bounded_sparse_collision_projection {κ : Type*} [Fintype κ] {n : ℕ}
    (v : κ → Fin n → ℤ) (C : ℕ) (hC : ∀ i,(activeLetters v i).card≤C) :
    ∃ w : Fin n → ℤ,
      (∀ i,1≤w i ∧ w i≤((4*C*(2*Fintype.card κ)^3+1:ℕ):ℤ)) ∧
      ∀ p : SignedQuad κ, project w (collisionForm v p)=0 ↔ collisionForm v p=0 := by
  classical
  let F := collisionForms v
  have hF : ∀ a∈F,a≠0 := fun a ha=>(Finset.mem_filter.mp ha).2
  have hB (i : Fin n) : (firstBucket F i).card<4*C*(2*Fintype.card κ)^3+1 := by
    change (firstBucket (collisionForms v) i).card < 4*C*(2*Fintype.card κ)^3+1
    exact Nat.lt_succ_of_le ((collision_bucket_card_le v i).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (hC i))))
  obtain ⟨w,hw,ha⟩ := bounded_bucket_avoidance F hF _ hB
  refine ⟨w,hw,?_⟩
  intro p
  constructor
  · intro h
    by_contra hz
    exact ha _ (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩,hz⟩) h
  · intro h
    rw [h]
    simp [project]

end ReflectedRepair

#print axioms ReflectedRepair.collision_bucket_card_le
#print axioms ReflectedRepair.bounded_sparse_collision_projection


namespace ReflectedRepair

/-- All actual graph marks have at most three units of coordinate mass. -/
theorem markCoord_l1_le_three {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (a : PrivateMark α ι) :
    (∑ j : α⊕ι,|markCoord pair a j|)≤3 := by
  classical
  rcases a with i | (P | P)
  · simp [Fintype.sum_sum_type,markCoord,apply_ite]
  · simp [Fintype.sum_sum_type,markCoord,apply_ite]
  · rw [Fintype.sum_sum_type]
    have h1 : (∑ i : α,|markCoord pair (.inr (.inr P)) (.inl i)|) = 2 := by
      simp only [markCoord,apply_ite,abs_neg,abs_one,abs_zero]
      rw [← Finset.sum_filter]
      have he : (univ : Finset α).filter (fun i=>i∈pair P)=pair P := by ext i; simp
      rw [he]
      simp [hp]
    have h2 : (∑ Q : ι,|markCoord pair (.inr (.inr P)) (.inr Q)|)=1 := by
      simp [markCoord,apply_ite]
    rw [h1,h2]
    norm_num

/-- A private coordinate is active on two old marks. A vertex coordinate
is active only on the vertex and its incident private minus marks. -/
theorem graph_active_letter_bound {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (D : ℕ) (hD : ∀ i : α, ((univ : Finset ι).filter (fun P=>i∈pair P)).card≤D)
    (j : α⊕ι) :
    ((univ : Finset (Bool×PrivateMark α ι)).filter
      (fun a=>signedMark (fun x=>markCoord pair x j) a≠0)).card≤2*(D+2) := by
  classical
  let V := (univ : Finset (PrivateMark α ι)).filter (fun a=>markCoord pair a j≠0)
  have he : ((univ : Finset (Bool×PrivateMark α ι)).filter
      (fun a=>signedMark (fun x=>markCoord pair x j) a≠0)) =
      (univ : Finset Bool) ×ˢ V := by
    ext a
    obtain ⟨b,x⟩ := a
    cases b <;> simp [V,signedMark]
  rw [he,Finset.card_product,Finset.card_univ]
  have hV : V.card≤D+2 := by
    rcases j with i | P
    · let E := (univ : Finset ι).filter (fun P=>i∈pair P)
      have hVE : V = {Sum.inl i} ∪ (E.image (fun P=>Sum.inr (Sum.inr P))) := by
        ext a
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases a with k | (Q | Q) <;> simp [E,markCoord]
      rw [hVE]
      have hh := Finset.card_union_le ({Sum.inl i} : Finset (PrivateMark α ι))
        (E.image (fun P=>Sum.inr (Sum.inr P)))
      rw [Finset.card_singleton] at hh
      have hec : (E.image (fun P => (Sum.inr (Sum.inr P) : PrivateMark α ι))).card≤E.card := Finset.card_image_le
      have hD' : E.card≤D := hD i
      omega
    · have hVE : V = {Sum.inr (Sum.inl P), Sum.inr (Sum.inr P)} := by
        ext a
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases a with k | (Q | Q) <;> simp [markCoord]
      rw [hVE]
      have h := Finset.card_insert_le (a:= (Sum.inr (Sum.inl P) : PrivateMark α ι))
        (s:={Sum.inr (Sum.inr P)})
      simp only [Finset.card_singleton] at h
      omega
  simpa using Nat.mul_le_mul_left 2 hV

/-- Sparse projection preserves exactly the signed relations of the
original radix embedding. -/
theorem projection_radix_signed_iff {κ : Type*} {n : ℕ}
    (v : κ → Fin n → ℤ) (hv : ∀ a i, |v a i|≤1)
    (w : Fin n → ℤ)
    (havoid : ∀ p : SignedQuad κ,project w (collisionForm v p)=0 ↔ collisionForm v p=0)
    (p : SignedQuad κ) :
    signedMark (fun a=>project w (v a)) p.1 + signedMark (fun a=>project w (v a)) p.2.1 =
      signedMark (fun a=>project w (v a)) p.2.2.1 + signedMark (fun a=>project w (v a)) p.2.2.2 ↔
    signedMark (fun a=>radix (v a)) p.1 + signedMark (fun a=>radix (v a)) p.2.1 =
      signedMark (fun a=>radix (v a)) p.2.2.1 + signedMark (fun a=>radix (v a)) p.2.2.2 := by
  let w₀ : Fin n → ℤ := fun i=>5^i.val
  have hsmall (q : Bool×κ) (i : Fin n) : |signedMark (fun a=>v a i) q|≤1 := by
    obtain ⟨b,a⟩ := q
    cases b <;> simpa [signedMark] using hv a i
  have hc (i : Fin n) : |collisionForm v p i|<5 := by
    have h1 := abs_le.mp (hsmall p.1 i)
    have h2 := abs_le.mp (hsmall p.2.1 i)
    have h3 := abs_le.mp (hsmall p.2.2.1 i)
    have h4 := abs_le.mp (hsmall p.2.2.2 i)
    unfold collisionForm
    exact abs_lt.mpr ⟨by omega,by omega⟩
  have hrad : project w₀ (collisionForm v p)=0 ↔ collisionForm v p=0 := by
    constructor
    · intro h
      exact funext (radix_zero _ hc h)
    · intro h
      rw [h]
      simp [project]
  have h1 := project_collision v w p
  have h2 := project_collision v w₀ p
  change project w₀ (collisionForm v p) =
    signedMark (fun a=>radix (v a)) p.1+
    signedMark (fun a=>radix (v a)) p.2.1-
    signedMark (fun a=>radix (v a)) p.2.2.1-
    signedMark (fun a=>radix (v a)) p.2.2.2 at h2
  constructor
  · intro h
    have hz : project w (collisionForm v p)=0 := by omega
    have hz' := hrad.mpr ((havoid p).mp hz)
    omega
  · intro h
    have hz : project w₀ (collisionForm v p)=0 := by omega
    have hz' := (havoid p).mpr (hrad.mp hz)
    omega

/-- Cubic-magnitude coordinates for graphs of bounded degree.
The signed Freiman relation transfers include every reflected repair. -/
theorem privateGraph_bounded_degree_projection {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2)
    (D : ℕ) (hD : ∀ i : α,((univ : Finset ι).filter (fun P=>i∈pair P)).card≤D) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a,|f a|≤(3:ℤ)*(4*(2*((D:ℤ)+2))*(2*(Fintype.card (PrivateMark α ι):ℤ))^3+1)) ∧
      ∀ p : SignedQuad (PrivateMark α ι),
        signedMark f p.1+signedMark f p.2.1 =
          signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
        signedMark (privateEncode pair) p.1+signedMark (privateEncode pair) p.2.1 =
          signedMark (privateEncode pair) p.2.2.1+signedMark (privateEncode pair) p.2.2.2 := by
  classical
  let v (a : PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) :=
    markCoord pair a ((Fintype.equivFin (α⊕ι)).symm i)
  have hv (a : PrivateMark α ι) (i : Fin (Fintype.card (α⊕ι))) : |v a i|≤1 :=
    markCoord_abs_le_one pair a _
  have hcap (i : Fin (Fintype.card (α⊕ι))) : (activeLetters v i).card≤2*(D+2) :=
    graph_active_letter_bound pair D hD ((Fintype.equivFin (α⊕ι)).symm i)
  obtain ⟨w,hw,ha⟩ := bounded_sparse_collision_projection v (2*(D+2)) hcap
  let B : ℤ := 4*(2*((D:ℤ)+2))*(2*(Fintype.card (PrivateMark α ι):ℤ))^3+1
  have hwB : ∀ i,1≤w i ∧ w i≤B := by
    intro i
    simpa [B] using hw i
  have hB : 0≤B := by positivity
  refine ⟨fun a=>project w (v a),?_,?_⟩
  · intro a
    have hl : (∑ i,|v a i|)≤3 := by
      have he : (∑ i,|v a i|) = ∑ j : α⊕ι,|markCoord pair a j| := by
        apply Fintype.sum_equiv (Fintype.equivFin (α⊕ι)).symm
        intro i
        rfl
      rw [he]
      exact markCoord_l1_le_three pair hp a
    calc
      _ ≤ B*(∑ i,|v a i|) := project_abs_le_l1 w (v a) B hwB
      _ ≤ B*3 := mul_le_mul_of_nonneg_left hl hB
      _ = _ := by dsimp [B]; ring
  · exact projection_radix_signed_iff v hv w ha

end ReflectedRepair

#print axioms ReflectedRepair.markCoord_l1_le_three
#print axioms ReflectedRepair.graph_active_letter_bound
#print axioms ReflectedRepair.projection_radix_signed_iff
#print axioms ReflectedRepair.privateGraph_bounded_degree_projection


namespace ReflectedRepair

/-- Transfer all graph-repair semantics from the canonical radix encoding to any exact signed projection. -/
theorem privateGraph_semantics_of_signed {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (hinj : Function.Injective pair)
    (f : PrivateMark α ι → ℤ)
    (hfg : ∀ p : SignedQuad (PrivateMark α ι),
      signedMark f p.1+signedMark f p.2.1 =
        signedMark f p.2.2.1+signedMark f p.2.2.2 ↔
      signedMark (privateEncode pair) p.1+signedMark (privateEncode pair) p.2.1 =
        signedMark (privateEncode pair) p.2.2.1+signedMark (privateEncode pair) p.2.2.2) :
    Function.Injective f ∧ Sidon (Set.range f) ∧
      (∀ a, -f a∉Set.range f) ∧
      (∀ a, Sidon (insert (-f a) (Set.range f))) ∧
      ∀ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ↔
        (∀ a b : ι⊕ι, Sum.inr a∈J → Sum.inr b∈J → a=b) ∧
        (∀ P,∃ i∈pair P,Sum.inl i∉J) := by
  classical
  let g := privateEncode pair
  have hg : Function.Injective g := privateEncode_injective pair hp hinj
  have hf : Function.Injective f := by
    intro a b he
    apply hg
    exact (signed_eq_iff f g hfg (true,a) (true,b)).mp (by simpa [signedMark] using he)
  have htransfer (I J : Set (PrivateMark α ι)) :
      Sidon (repaired 0 (f '' I) (f '' J)) ↔ Sidon (repaired 0 (g '' I) (g '' J)) := by
    rw [←repairLabels_image,←repairLabels_image]
    exact signed_sidon_iff f g hfg (repairLabels I J)
  refine ⟨hf,?_,?_,?_,?_⟩
  · have hs := htransfer ∅ Set.univ
    have hsets (q : PrivateMark α ι → ℤ) : repaired 0 (q '' ∅) (q '' Set.univ) = Set.range q := by
      simp [repaired,reflect]
    rw [hsets f,hsets g] at hs
    exact hs.mpr (privateEncode_sidon pair hp hinj)
  · intro a ⟨b,he⟩
    have he' : signedMark f (false,a)=signedMark f (true,b) := by simpa [signedMark] using he.symm
    have hh := (signed_eq_iff f g hfg (false,a) (true,b)).mp he'
    exact privateEncode_neg_disjoint pair hp a b (by simpa [signedMark,g] using hh)
  · intro a
    have hs := htransfer {a} Set.univ
    have hsets (q : PrivateMark α ι → ℤ) : repaired 0 (q '' {a}) (q '' Set.univ) = insert (-q a) (Set.range q) := by
      ext x
      simp [repaired,reflect]
    rw [hsets f,hsets g] at hs
    exact hs.mpr (privateEncode_single_safe pair hp hinj a)
  · intro J
    have h' := htransfer (Set.range (Sum.inr : ι⊕ι → PrivateMark α ι)) (↑J : Set (PrivateMark α ι))
    have he (q : PrivateMark α ι → ℤ) :
        q '' Set.range (Sum.inr : ι⊕ι → PrivateMark α ι) =
          Set.range (fun x : ι⊕ι => q (.inr x)) := by
      ext x
      constructor
      · rintro ⟨p,⟨a,rfl⟩,rfl⟩
        exact ⟨a,rfl⟩
      · rintro ⟨a,rfl⟩
        exact ⟨.inr a,⟨a,rfl⟩,rfl⟩
    rw [he f,he g] at h'
    exact h'.trans (privateGraph_repair_iff pair hp hinj J)


/-- The exact decision reduction depends only on the graph repair semantics, not on coordinates. -/
theorem privateGraph_decision_of_semantics {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (f : PrivateMark α ι → ℤ) (hf : Function.Injective f)
    (hR : ∀ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ↔
        (∀ a b : ι⊕ι, Sum.inr a∈J → Sum.inr b∈J → a=b) ∧
        (∀ P,∃ i∈pair P,Sum.inl i∉J)) :
    ∀ t : ℕ,
      (∃ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ∧
        ((univ \ J).image f).card≤2*Fintype.card ι-1+t) ↔
      (∃ C : Finset α, (∀ P,∃ i∈pair P,i∈C) ∧ C.card≤t) := by
  classical
  intro t
  constructor
  · rintro ⟨J,hJ,hdel⟩
    obtain ⟨hcap,hcover⟩ := (hR J).mp hJ
    let C : Finset α := (univ : Finset α).filter (fun i=>Sum.inl i∉J)
    let T : Finset (ι⊕ι) := (univ : Finset (ι⊕ι)).filter (fun p=>Sum.inr p∈J)
    have hc : ∀ P,∃ i∈pair P,i∈C := by
      intro P
      obtain ⟨i,hi,hn⟩ := hcover P
      exact ⟨i,hi,by simp [C,hn]⟩
    have hT : T.card≤1 := by
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hcap a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    change (univ \ J).card=C.card+_ at h1
    change _+T.card=_ at h2
    rw [Finset.card_image_of_injective _ hf] at hdel
    exact ⟨C,hc,by omega⟩
  · rintro ⟨C,hC,hsize⟩
    let p : ι := Classical.choice inferInstance
    let J : Finset (PrivateMark α ι) :=
      ((univ \ C).image Sum.inl) ∪ {Sum.inr (Sum.inl p)}
    have hV (i : α) : Sum.inl i∈J ↔ i∉C := by simp [J]
    have hP (q : ι⊕ι) : Sum.inr q∈J ↔ q=Sum.inl p := by simp [J]
    have hsafe := (hR J).mpr ⟨
      fun a b ha hb => ((hP a).mp ha).trans ((hP b).mp hb).symm,
      fun P => by
        obtain ⟨i,hi,hiC⟩ := hC P
        exact ⟨i,hi,fun h => (hV i).mp h hiC⟩⟩
    refine ⟨J,hsafe,?_⟩
    rw [Finset.card_image_of_injective _ hf]
    have h1 := privateGraph_deleted_count J
    have h2 := privateGraph_private_deleted_count J
    have hv : ((univ : Finset α).filter (fun i=>Sum.inl i∉J))=C := by
      ext i
      simp [hV]
    have ht : ((univ : Finset (ι⊕ι)).filter (fun q=>Sum.inr q∈J))={Sum.inl p} := by
      ext q
      simp [hP]
    rw [hv] at h1
    rw [ht,Finset.card_singleton] at h2
    omega


/-- Exact Vertex Cover reduction with cubic-size coordinates for every bounded-degree graph. -/
theorem privateGraph_bounded_degree_decision {α ι : Type*} [Fintype α] [Fintype ι]
    [Nonempty ι] [DecidableEq α] [DecidableEq ι] (pair : ι → Finset α)
    (hp : ∀ P,(pair P).card=2) (hinj : Function.Injective pair)
    (D : ℕ) (hD : ∀ i : α,((univ : Finset ι).filter (fun P=>i∈pair P)).card≤D) :
    ∃ f : PrivateMark α ι → ℤ,
      (∀ a,|f a|≤(3:ℤ)*(4*(2*((D:ℤ)+2))*(2*(Fintype.card (PrivateMark α ι):ℤ))^3+1)) ∧
      Function.Injective f ∧ Sidon (Set.range f) ∧
      (∀ a,-f a∉Set.range f) ∧ (∀ a,Sidon (insert (-f a) (Set.range f))) ∧
      ∀ t : ℕ,
      (∃ J : Finset (PrivateMark α ι),
        Sidon (repaired 0 (Set.range (fun p : ι⊕ι => f (.inr p)))
          (f '' (↑J : Set (PrivateMark α ι)))) ∧
        ((univ \ J).image f).card≤2*Fintype.card ι-1+t) ↔
      (∃ C : Finset α, (∀ P,∃ i∈pair P,i∈C) ∧ C.card≤t) := by
  classical
  obtain ⟨f,hb,hfg⟩ := privateGraph_bounded_degree_projection pair hp D hD
  obtain ⟨hf,hA,hd,hs,hR⟩ := privateGraph_semantics_of_signed pair hp hinj f hfg
  exact ⟨f,hb,hf,hA,hd,hs,privateGraph_decision_of_semantics pair f hf hR⟩

end ReflectedRepair

#print axioms ReflectedRepair.privateGraph_semantics_of_signed
#print axioms ReflectedRepair.privateGraph_decision_of_semantics
#print axioms ReflectedRepair.privateGraph_bounded_degree_decision
