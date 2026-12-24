import ReflectedLinearTripleGadget

open Finset
open scoped BigOperators
namespace ReflectedRepair

/-- A finite Steiner triple design, with the exact two-point incidence
axiom. We use a finite set of blocks to rule out repeated labels. -/
structure SteinerDesign (α : Type*) [DecidableEq α] where
  blocks : Finset (Finset α)
  card_three : ∀ T∈blocks,T.card=3
  pair_unique : ∀ T∈blocks,∀ U∈blocks,∀ x y : α,x≠y →
    x∈T → y∈T → x∈U → y∈U → T=U
  pair_cover : ∀ x y : α,x≠y → ∃ T∈blocks,x∈T ∧ y∈T

def blockDegree {α : Type*} [DecidableEq α] (B : Finset (Finset α)) (i : α) : ℕ :=
  (B.filter (fun T=>i∈T)).card

theorem steiner_blocks_linear {α : Type*} [DecidableEq α] (D : SteinerDesign α)
    (T U : ↥D.blocks) (h : T≠U) : (T.val∩U.val).card≤1 := by
  by_contra! hn
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hn
  exact h (Subtype.ext (D.pair_unique T.val T.property U.val U.property
    x y hxy (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
      (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hy).2))

/-- The partner pairs of the blocks through i partition all other
vertices, giving twice its degree exactly. -/
theorem steiner_blockDegree {α : Type*} [Fintype α] [DecidableEq α]
    (D : SteinerDesign α) (i : α) :
    2*blockDegree D.blocks i=Fintype.card α-1 := by
  classical
  let B := D.blocks.filter (fun T=>i∈T)
  have hdis : (↑B : Set (Finset α)).PairwiseDisjoint (fun T=>T.erase i) := by
    intro T hT U hU hne
    change T∈B at hT
    change U∈B at hU
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hT' := Finset.mem_filter.mp hT
    have hU' := Finset.mem_filter.mp hU
    have hx' := Finset.mem_erase.mp hx
    have hy' := Finset.mem_erase.mp hy
    exact hne (D.pair_unique T hT'.1 U hU'.1 x i hx'.1 hx'.2 hT'.2 hy'.2 hU'.2)
  have hcover : B.biUnion (fun T=>T.erase i)=univ.erase i := by
    ext x
    constructor
    · intro hx
      obtain ⟨T,_,h⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h).1,Finset.mem_univ _⟩
    · intro hx
      obtain ⟨T,hT,hxT,hiT⟩ := D.pair_cover x i (Finset.mem_erase.mp hx).1
      exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,hiT⟩,
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,hxT⟩⟩
  have hcard : (B.biUnion (fun T=>T.erase i)).card=∑ T∈B,(T.erase i).card :=
    Finset.card_biUnion hdis
  have htwo : ∀ T∈B,(T.erase i).card=2 := by
    intro T hT
    have h:=Finset.mem_filter.mp hT
    rw [Finset.card_erase_of_mem h.2,D.card_three T h.1]
  rw [hcover,Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ] at hcard
  rw [Finset.sum_congr rfl htwo] at hcard
  have he : (∑ _T∈B, (2:ℕ))=2*B.card := by simp [mul_comm]
  rw [he] at hcard
  exact hcard.symm

/-- The same degree under the finite block-label type used by the
integer reflected-repair theorem. -/
theorem blockDegree_eq_tripleDegree {α : Type*} [DecidableEq α]
    (B : Finset (Finset α)) (i : α) :
    tripleDegree (fun T : ↥B=>T.val) i=blockDegree B i := by
  classical
  let F := (univ : Finset ↥B).filter (fun T=>i∈T.val)
  have he : F.image Subtype.val=B.filter (fun T=>i∈T) := by
    ext T
    constructor
    · intro h
      obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨U.property,(Finset.mem_filter.mp hU).2⟩
    · intro h
      obtain ⟨hB,hi⟩ := Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨T,hB⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  change F.card=_
  rw [← Finset.card_image_of_injective _ Subtype.val_injective,he]
  rfl

def survivingBlocks {α : Type*} [DecidableEq α] (B : Finset (Finset α))
    (R : Finset α) : Finset (Finset α) :=
  B.filter (fun T=>Disjoint T R)

/-- Deleting a set R can destroy at most |R| blocks at a surviving
vertex. This is a local, sharp loss certificate rather than a count of
the remaining blocks in the whole design. -/
theorem steiner_degree_delete {α : Type*} [DecidableEq α] (D : SteinerDesign α)
    (R : Finset α) (i : α) (hi : i∉R) :
    blockDegree D.blocks i≤blockDegree (survivingBlocks D.blocks R) i+R.card := by
  classical
  let B := D.blocks.filter (fun T=>i∈T)
  let G := (survivingBlocks D.blocks R).filter (fun T=>i∈T)
  have hg : G⊆B := by
    intro T hT
    have h:=Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1,h.2⟩
  have hc (j : α) (hj : j∈R) : (B.filter (fun T=>j∈T)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro T hT U hU
    have hT' := Finset.mem_filter.mp hT
    have hU' := Finset.mem_filter.mp hU
    have t := Finset.mem_filter.mp hT'.1
    have u := Finset.mem_filter.mp hU'.1
    exact D.pair_unique T t.1 U u.1 i j (fun he=>hi (he.symm ▸ hj)) t.2 hT'.2 u.2 hU'.2
  have hb : B\G⊆R.biUnion (fun j=>B.filter (fun T=>j∈T)) := by
    intro T hT
    obtain ⟨hB,hn⟩ := Finset.mem_sdiff.mp hT
    have h := Finset.mem_filter.mp hB
    have hnd : ¬Disjoint T R := by
      intro hd
      exact hn (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1,hd⟩,h.2⟩)
    rw [Finset.disjoint_left] at hnd
    push Not at hnd
    obtain ⟨j,hj,hjR⟩ := hnd
    exact Finset.mem_biUnion.mpr ⟨j,hjR,Finset.mem_filter.mpr ⟨hB,hj⟩⟩
  have hbad : (B\G).card≤R.card := by
    calc
      _ ≤ (R.biUnion (fun j=>B.filter (fun T=>j∈T))).card := Finset.card_le_card hb
      _ ≤ ∑ j∈R,(B.filter (fun T=>j∈T)).card := Finset.card_biUnion_le
      _ ≤ ∑ _j∈R,1 := Finset.sum_le_sum hc
      _ = R.card := by simp
  have hsplit := Finset.card_sdiff_add_card_eq_card hg
  change B.card≤G.card+R.card
  omega

end ReflectedRepair

#print axioms ReflectedRepair.steiner_blocks_linear
#print axioms ReflectedRepair.steiner_blockDegree
#print axioms ReflectedRepair.blockDegree_eq_tripleDegree
#print axioms ReflectedRepair.steiner_degree_delete


namespace ReflectedRepair

/-- A surviving block as a finite set of the surviving vertex type. -/
def restrictedTriple {α : Type*} [DecidableEq α] (B : Finset (Finset α)) (R : Finset α)
    (T : ↥(survivingBlocks B R)) : Finset {x : α // x∉R} :=
  T.val.subtype (fun x=>x∉R)

theorem restrictedTriple_card {α : Type*} [DecidableEq α] (D : SteinerDesign α)
    (R : Finset α) (T : ↥(survivingBlocks D.blocks R)) :
    (restrictedTriple D.blocks R T).card=3 := by
  classical
  have hT := Finset.mem_filter.mp T.property
  have hEq : T.val.filter (fun x=>x∉R)=T.val := by
    ext x
    constructor
    · exact fun h=>(Finset.mem_filter.mp h).1
    · intro hx
      exact Finset.mem_filter.mpr ⟨hx,fun hr=>Finset.disjoint_left.mp hT.2 hx hr⟩
  rw [restrictedTriple,Finset.card_subtype,hEq,D.card_three T.val hT.1]

theorem restrictedTriple_linear {α : Type*} [DecidableEq α] (D : SteinerDesign α)
    (R : Finset α) (T U : ↥(survivingBlocks D.blocks R)) (hne : T≠U) :
    (restrictedTriple D.blocks R T∩restrictedTriple D.blocks R U).card≤1 := by
  classical
  by_contra! hn
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hn
  have hT := (Finset.mem_filter.mp T.property).1
  have hU := (Finset.mem_filter.mp U.property).1
  have hx' := Finset.mem_inter.mp hx
  have hy' := Finset.mem_inter.mp hy
  have hxT : x.val∈T.val := by simpa [restrictedTriple] using hx'.1
  have hxU : x.val∈U.val := by simpa [restrictedTriple] using hx'.2
  have hyT : y.val∈T.val := by simpa [restrictedTriple] using hy'.1
  have hyU : y.val∈U.val := by simpa [restrictedTriple] using hy'.2
  exact hne (Subtype.ext (D.pair_unique T.val hT U.val hU x.val y.val
    (fun h=>hxy (Subtype.ext h)) hxT hyT hxU hyU))

theorem restrictedTriple_degree {α : Type*} [DecidableEq α] (D : SteinerDesign α)
    (R : Finset α) (i : {x : α // x∉R}) :
    tripleDegree (restrictedTriple D.blocks R) i =
      blockDegree (survivingBlocks D.blocks R) i.val := by
  classical
  have he : ((univ : Finset ↥(survivingBlocks D.blocks R)).filter
      (fun P=>i∈restrictedTriple D.blocks R P)) =
        univ.filter (fun P=>i.val∈P.val) := by
    ext P
    simp [restrictedTriple]
  unfold tripleDegree
  rw [he]
  exact blockDegree_eq_tripleDegree (survivingBlocks D.blocks R) i.val

theorem restrictedTriple_vertex_card {α : Type*} [Fintype α] [DecidableEq α]
    (R : Finset α) :
    Fintype.card {x : α // x∉R}=Fintype.card α-R.card := by
  classical
  rw [Fintype.card_subtype]
  have he : (univ : Finset α).filter (fun x=>x∉R)=univ\R := by ext x; simp
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]

theorem restrictedTriple_degree_lower {α : Type*} [Fintype α] [DecidableEq α]
    (D : SteinerDesign α) (R : Finset α) (i : {x : α // x∉R}) :
    (Fintype.card α-1)/2-R.card≤tripleDegree (restrictedTriple D.blocks R) i := by
  have h1 := steiner_blockDegree D i.val
  have h2 := steiner_degree_delete D R i.val i.property
  rw [restrictedTriple_degree]
  omega

end ReflectedRepair

#print axioms ReflectedRepair.restrictedTriple_card
#print axioms ReflectedRepair.restrictedTriple_linear
#print axioms ReflectedRepair.restrictedTriple_degree
#print axioms ReflectedRepair.restrictedTriple_vertex_card
#print axioms ReflectedRepair.restrictedTriple_degree_lower


namespace ReflectedRepair

/-- A cyclic three-layer successor. -/
def layerNext (i : Fin 3) : Fin 3 := i+1

theorem layerNext_ne (i : Fin 3) : layerNext i≠i := by fin_cases i <;> decide
theorem layerNext_twice_ne (i : Fin 3) : layerNext (layerNext i)≠i := by fin_cases i <;> decide
theorem layerNext_orientation (i j : Fin 3) (h : i≠j) :
    j=layerNext i ∨ i=layerNext j := by fin_cases i <;> fin_cases j <;> first | contradiction | decide

/-- Ordinary blocks are shared by the Bose and Skolem constructions. -/
def ordinaryBlock {Q : Type*} [DecidableEq Q] (op : Q→Q→Q)
    (a b : Q) (j : Fin 3) : Finset (Q×Fin 3) :=
  {(a,j),(b,j),(op a b,layerNext j)}

theorem ordinaryBlock_card {Q : Type*} [DecidableEq Q] (op : Q→Q→Q)
    (a b : Q) (hab : a≠b) (j : Fin 3) :
    (ordinaryBlock op a b j).card=3 := by
  have hnext:=layerNext_ne j
  simp [ordinaryBlock,hab,Ne.symm hnext,Finset.card_insert_of_notMem]

theorem ordinaryBlock_swap {Q : Type*} [DecidableEq Q] (op : Q→Q→Q)
    (hcomm : ∀ a b,op a b=op b a) (a b : Q) (j : Fin 3) :
    ordinaryBlock op a b j=ordinaryBlock op b a j := by
  unfold ordinaryBlock
  rw [hcomm a b]
  ext x
  simp [or_left_comm]

/-- A pair in one layer determines the two base points of the ordinary
block. This holds for an arbitrary operation, with no quasigroup premise. -/
theorem ordinary_same_pair {Q : Type*} [DecidableEq Q] (op : Q→Q→Q)
    {a b x y : Q} {j i : Fin 3} (hxy : x≠y)
    (hx : (x,i)∈ordinaryBlock op a b j)
    (hy : (y,i)∈ordinaryBlock op a b j) :
    j=i ∧ ((x=a ∧ y=b) ∨ (x=b ∧ y=a)) := by
  have hn := layerNext_ne j
  simp only [ordinaryBlock,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hx hy
  rcases hx with ⟨hx,hij⟩|⟨hx,hij⟩|⟨hx,hij⟩
  · rcases hy with ⟨hy,hyj⟩|⟨hy,hyj⟩|⟨hy,hyj⟩
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact ⟨hij.symm,Or.inl ⟨hx,hy⟩⟩
    · exact False.elim (hn (hyj.symm.trans hij))
  · rcases hy with ⟨hy,hyj⟩|⟨hy,hyj⟩|⟨hy,hyj⟩
    · exact ⟨hij.symm,Or.inr ⟨hx,hy⟩⟩
    · exact False.elim (hxy (hx.trans hy.symm))
    · exact False.elim (hn (hyj.symm.trans hij))
  · rcases hy with ⟨hy,hyj⟩|⟨hy,hyj⟩|⟨hy,hyj⟩
    · exact False.elim (hn (hij.symm.trans hyj))
    · exact False.elim (hn (hij.symm.trans hyj))
    · exact False.elim (hxy (hx.trans hy.symm))

/-- A pair in consecutive layers fixes the ordinary block's base
layer and the quasigroup equation for its other base point. -/
theorem ordinary_next_pair {Q : Type*} [DecidableEq Q] (op : Q→Q→Q)
    {a b x y : Q} {j i : Fin 3}
    (hx : (x,i)∈ordinaryBlock op a b j)
    (hy : (y,layerNext i)∈ordinaryBlock op a b j) :
    j=i ∧ ((x=a ∧ y=op a b) ∨ (x=b ∧ y=op a b)) := by
  have hnj := layerNext_ne j
  have hni := layerNext_ne i
  have ht := layerNext_twice_ne j
  simp only [ordinaryBlock,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hx hy
  rcases hx with hx|hx|hx <;> rcases hy with hy|hy|hy <;> aesop

end ReflectedRepair

#print axioms ReflectedRepair.layerNext_ne
#print axioms ReflectedRepair.layerNext_twice_ne
#print axioms ReflectedRepair.layerNext_orientation
#print axioms ReflectedRepair.ordinaryBlock_card
#print axioms ReflectedRepair.ordinaryBlock_swap
#print axioms ReflectedRepair.ordinary_same_pair
#print axioms ReflectedRepair.ordinary_next_pair
