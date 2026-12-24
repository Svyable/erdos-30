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


namespace ReflectedRepair

def verticalBlock {Q : Type*} [DecidableEq Q] (x : Q) : Finset (Q×Fin 3) :=
  {(x,0),(x,1),(x,2)}

theorem verticalBlock_mem {Q : Type*} [DecidableEq Q] (x y : Q) (i : Fin 3) :
    (x,i)∈verticalBlock y ↔ x=y := by
  fin_cases i <;> simp [verticalBlock]

theorem verticalBlock_card {Q : Type*} [DecidableEq Q] (x : Q) :
    (verticalBlock x).card=3 := by
  simp [verticalBlock,Finset.card_insert_of_notMem]

/-- Bose construction over a finite commutative idempotent quasigroup. -/
def boseBlocks {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q) :
    Finset (Finset (Q×Fin 3)) :=
  (univ.image verticalBlock) ∪
    ((univ : Finset (Q×Q×Fin 3)).filter (fun p=>p.1≠p.2.1)).image
      (fun p=>ordinaryBlock op p.1 p.2.1 p.2.2)

theorem boseBlocks_cases {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    {T : Finset (Q×Fin 3)} (hT : T∈boseBlocks op) :
    (∃ a,T=verticalBlock a) ∨
      ∃ a b : Q,∃ j : Fin 3,a≠b ∧ T=ordinaryBlock op a b j := by
  classical
  rcases Finset.mem_union.mp hT with h|h
  · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
    exact Or.inl ⟨a,rfl⟩
  · obtain ⟨⟨a,b,j⟩,hp,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr ⟨a,b,j,(Finset.mem_filter.mp hp).2,rfl⟩

theorem vertical_mem_bose {Q : Type*} [Fintype Q] [DecidableEq Q]
    (op : Q→Q→Q) (x : Q) : verticalBlock x∈boseBlocks op :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

theorem ordinary_mem_bose {Q : Type*} [Fintype Q] [DecidableEq Q]
    (op : Q→Q→Q) (a b : Q) (j : Fin 3) (hab : a≠b) :
    ordinaryBlock op a b j∈boseBlocks op :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a,b,j),Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,hab⟩,rfl⟩)

theorem boseBlock_card {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (T : Finset (Q×Fin 3)) (hT : T∈boseBlocks op) : T.card=3 := by
  rcases boseBlocks_cases op hT with ⟨a,rfl⟩|⟨a,b,j,hab,rfl⟩
  · exact verticalBlock_card a
  · exact ordinaryBlock_card op a b hab j

theorem bose_same_pair {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (hcomm : ∀ a b,op a b=op b a) {T : Finset (Q×Fin 3)} (hT : T∈boseBlocks op)
    {x y : Q} {i : Fin 3} (hne : x≠y) (hx : (x,i)∈T) (hy : (y,i)∈T) :
    T=ordinaryBlock op x y i := by
  rcases boseBlocks_cases op hT with ⟨a,rfl⟩|⟨a,b,j,_,rfl⟩
  · exact False.elim (hne (((verticalBlock_mem x a i).mp hx).trans
      ((verticalBlock_mem y a i).mp hy).symm))
  · obtain ⟨hj,h⟩ := ordinary_same_pair op hne hx hy
    subst j
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · subst x
      subst y
      rfl
    · subst x
      subst y
      exact ordinaryBlock_swap op hcomm a b i

theorem bose_next_pair {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (hcomm : ∀ a b,op a b=op b a) {T : Finset (Q×Fin 3)} (hT : T∈boseBlocks op)
    {x y : Q} {i : Fin 3} (hx : (x,i)∈T) (hy : (y,layerNext i)∈T) :
    (y=x ∧ T=verticalBlock x) ∨
      ∃ z,z≠x ∧ op x z=y ∧ T=ordinaryBlock op x z i := by
  rcases boseBlocks_cases op hT with ⟨a,rfl⟩|⟨a,b,j,hab,rfl⟩
  · have hxa := (verticalBlock_mem x a i).mp hx
    have hya := (verticalBlock_mem y a (layerNext i)).mp hy
    exact Or.inl ⟨hya.trans hxa.symm,congrArg verticalBlock hxa.symm⟩
  · obtain ⟨hj,h⟩ := ordinary_next_pair op hx hy
    subst j
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · subst x
      exact Or.inr ⟨b,hab.symm,hy.symm,rfl⟩
    · subst x
      exact Or.inr ⟨a,hab, (hcomm b a).trans hy.symm,ordinaryBlock_swap op hcomm a b i⟩

/-- Pair uniqueness for the full Bose family. -/
theorem bose_pair_unique {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (hcomm : ∀ a b,op a b=op b a) (hidem : ∀ a,op a a=a)
    (hinj : ∀ a,Function.Injective (op a)) :
    ∀ T∈boseBlocks op,∀ U∈boseBlocks op,∀ x y : Q×Fin 3,x≠y →
      x∈T→y∈T→x∈U→y∈U→T=U := by
  have next_unique (T U : Finset (Q×Fin 3)) (hT : T∈boseBlocks op) (hU : U∈boseBlocks op)
      (x y : Q) (i : Fin 3) (hx : (x,i)∈T) (hy : (y,layerNext i)∈T)
      (hx' : (x,i)∈U) (hy' : (y,layerNext i)∈U) : T=U := by
    rcases bose_next_pair op hcomm hT hx hy with ⟨hy,hT'⟩|⟨z,hz,hz',hT'⟩
    · rcases bose_next_pair op hcomm hU hx' hy' with ⟨_,hU'⟩|⟨z,hz,hz',hU'⟩
      · exact hT'.trans hU'.symm
      · exact False.elim (hz (hinj x (hz'.trans (hy.trans (hidem x).symm))))
    · rcases bose_next_pair op hcomm hU hx' hy' with ⟨hy,hU'⟩|⟨w,_,hw',hU'⟩
      · exact False.elim (hz (hinj x (hz'.trans (hy.trans (hidem x).symm))))
      · have he : z=w := hinj x (hz'.trans hw'.symm)
        rw [hT',hU',he]
  rintro T hT U hU ⟨x,i⟩ ⟨y,j⟩ hne hx hy hx' hy'
  by_cases hij : i=j
  · subst j
    have hxy : x≠y := fun he=>hne (Prod.ext he rfl)
    exact (bose_same_pair op hcomm hT hxy hx hy).trans
      (bose_same_pair op hcomm hU hxy hx' hy').symm
  · rcases layerNext_orientation i j hij with rfl|hi
    · exact next_unique T U hT hU x y i hx hy hx' hy'
    · subst i
      exact next_unique T U hT hU y x j hy hx hy' hx'

/-- Pair coverage using only the row-surjectivity of the quasigroup. -/
theorem bose_pair_cover {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (hidem : ∀ a,op a a=a) (hsur : ∀ a,Function.Surjective (op a)) :
    ∀ x y : Q×Fin 3,x≠y → ∃ T∈boseBlocks op,x∈T ∧ y∈T := by
  have next_cover (x y : Q) (i : Fin 3) :
      ∃ T∈boseBlocks op,(x,i)∈T ∧ (y,layerNext i)∈T := by
    by_cases he : x=y
    · subst y
      exact ⟨verticalBlock x,vertical_mem_bose op x,
        (verticalBlock_mem x x i).mpr rfl,(verticalBlock_mem x x _).mpr rfl⟩
    · obtain ⟨z,hz⟩ := hsur x y
      have hxz : x≠z := by
        intro h
        subst z
        exact he ((hidem x).symm.trans hz)
      refine ⟨ordinaryBlock op x z i,ordinary_mem_bose op x z i hxz,?_,?_⟩
      · simp [ordinaryBlock]
      · simp [ordinaryBlock,hz]
  rintro ⟨x,i⟩ ⟨y,j⟩ hne
  by_cases hij : i=j
  · subst j
    have hxy : x≠y := fun h=>hne (Prod.ext h rfl)
    exact ⟨ordinaryBlock op x y i,ordinary_mem_bose op x y i hxy,
      by simp [ordinaryBlock],by simp [ordinaryBlock]⟩
  · rcases layerNext_orientation i j hij with rfl|hi
    · exact next_cover x y i
    · subst i
      obtain ⟨T,hT,hy,hx⟩ := next_cover y x j
      exact ⟨T,hT,hx,hy⟩

def boseDesign {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q→Q→Q)
    (hcomm : ∀ a b,op a b=op b a) (hidem : ∀ a,op a a=a)
    (hbij : ∀ a,Function.Bijective (op a)) : SteinerDesign (Q×Fin 3) :=
  ⟨boseBlocks op,boseBlock_card op,bose_pair_unique op hcomm hidem (fun a=>(hbij a).1),
    bose_pair_cover op hidem (fun a=>(hbij a).2)⟩

end ReflectedRepair

#print axioms ReflectedRepair.verticalBlock_mem
#print axioms ReflectedRepair.verticalBlock_card
#print axioms ReflectedRepair.boseBlocks_cases
#print axioms ReflectedRepair.boseBlock_card
#print axioms ReflectedRepair.bose_same_pair
#print axioms ReflectedRepair.bose_next_pair
#print axioms ReflectedRepair.bose_pair_unique
#print axioms ReflectedRepair.bose_pair_cover
#print axioms ReflectedRepair.boseDesign


namespace ReflectedRepair

/-- On the cyclic group of odd order, the average is a commutative
idempotent quasigroup. The displayed inverse is valid also at m = 0. -/
theorem odd_two_mul_half (m : ℕ) :
    (2 : ZMod (2*m+1)) * ((m : ZMod (2*m+1))+1)=1 := by
  have hz : ((2*m+1 : ℕ) : ZMod (2*m+1))=0 := ZMod.natCast_self _
  push_cast at hz
  linear_combination hz

def oddAverage (m : ℕ) (a b : ZMod (2*m+1)) : ZMod (2*m+1) :=
  (a+b)*((m : ZMod (2*m+1))+1)

theorem oddAverage_comm (m : ℕ) (a b : ZMod (2*m+1)) :
    oddAverage m a b=oddAverage m b a := by
  unfold oddAverage
  ring

theorem oddAverage_idem (m : ℕ) (a : ZMod (2*m+1)) :
    oddAverage m a a=a := by
  unfold oddAverage
  calc
    _ = (2*((m : ZMod (2*m+1))+1))*a := by ring
    _ = a := by rw [odd_two_mul_half,one_mul]

theorem oddAverage_bijective (m : ℕ) (a : ZMod (2*m+1)) :
    Function.Bijective (oddAverage m a) := by
  have hc (b : ZMod (2*m+1)) : 2*oddAverage m a b=a+b := by
    unfold oddAverage
    calc
      _ = (2*((m : ZMod (2*m+1))+1))*(a+b) := by ring
      _ = _ := by rw [odd_two_mul_half,one_mul]
  constructor
  · intro b c h
    apply add_left_cancel (a := a)
    rw [← hc b,← hc c,h]
  · intro b
    refine ⟨2*b-a,?_⟩
    unfold oddAverage
    calc
      _ = (2*((m : ZMod (2*m+1))+1))*b := by ring
      _ = b := by rw [odd_two_mul_half,one_mul]

/-- Explicit triple design for every number of vertices congruent to 3
modulo 6. No design existence theorem is assumed. -/
def oddCyclicBose (m : ℕ) : SteinerDesign (ZMod (2*m+1)×Fin 3) := by
  letI : NeZero (2*m+1) := ⟨by omega⟩
  exact boseDesign (oddAverage m) (oddAverage_comm m) (oddAverage_idem m)
    (oddAverage_bijective m)

end ReflectedRepair

#print axioms ReflectedRepair.odd_two_mul_half
#print axioms ReflectedRepair.oddAverage_comm
#print axioms ReflectedRepair.oddAverage_idem
#print axioms ReflectedRepair.oddAverage_bijective
#print axioms ReflectedRepair.oddCyclicBose


namespace ReflectedRepair

def layerPrev (i : Fin 3) : Fin 3 := i+2
theorem layerPrev_next (i : Fin 3) : layerPrev (layerNext i)=i := by
  fin_cases i <;> decide
theorem layerNext_prev (i : Fin 3) : layerNext (layerPrev i)=i := by
  fin_cases i <;> decide

/-- The two halves of the quasigroup used in the even-order construction.
The diagonal collapses each pair of corresponding elements to its lower half. -/
structure HalfQuasigroup (Q L : Type*) where
  low : L→Q
  high : L→Q
  base : Q→L
  op : Q→Q→Q
  base_low : ∀ l,base (low l)=l
  base_high : ∀ l,base (high l)=l
  disjoint : ∀ l k,low l≠high k
  halves : ∀ x,x=low (base x) ∨ x=high (base x)
  comm : ∀ a b,op a b=op b a
  diagonal : ∀ a,op a a=low (base a)
  bij : ∀ a,Function.Bijective (op a)

def finiteBlock {Q : Type*} [DecidableEq Q] (T : Finset (Q×Fin 3)) :
    Finset (Option (Q×Fin 3)) := T.image some

@[simp] theorem finiteBlock_mem {Q : Type*} [DecidableEq Q]
    (T : Finset (Q×Fin 3)) (x : Q×Fin 3) :
    some x∈finiteBlock T ↔ x∈T := by simp [finiteBlock]

@[simp] theorem none_not_mem_finiteBlock {Q : Type*} [DecidableEq Q]
    (T : Finset (Q×Fin 3)) : none∉finiteBlock T := by simp [finiteBlock]

theorem finiteBlock_card {Q : Type*} [DecidableEq Q] (T : Finset (Q×Fin 3)) :
    (finiteBlock T).card=T.card := by
  unfold finiteBlock
  apply Finset.card_image_of_injective
  intro a b h
  simpa using h

def infinityBlock {Q L : Type*} [DecidableEq Q] (D : HalfQuasigroup Q L)
    (l : L) (j : Fin 3) : Finset (Option (Q×Fin 3)) :=
  {none,some (D.high l,j),some (D.low l,layerNext j)}

theorem infinityBlock_card {Q L : Type*} [DecidableEq Q]
    (D : HalfQuasigroup Q L) (l : L) (j : Fin 3) :
    (infinityBlock D l j).card=3 := by
  have hn := layerNext_ne j
  simp [infinityBlock,Ne.symm hn,Finset.card_insert_of_notMem]

theorem infinityBlock_mem {Q L : Type*} [DecidableEq Q]
    (D : HalfQuasigroup Q L) (l : L) (j i : Fin 3) (x : Q) :
    some (x,i)∈infinityBlock D l j ↔
       (x=D.high l ∧ i=j) ∨ (x=D.low l ∧ i=layerNext j) := by
  simp [infinityBlock]

/-- Every ordinary block is retained. Vertical blocks and blocks through
the extra vertex repair exactly the missing diagonal pairs. -/
def skolemBlocks {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) : Finset (Finset (Option (Q×Fin 3))) :=
  ((univ : Finset L).image (fun l=>finiteBlock (verticalBlock (D.low l))) ∪
    ((univ : Finset (Q×Q×Fin 3)).filter (fun p=>p.1≠p.2.1)).image
      (fun p=>finiteBlock (ordinaryBlock D.op p.1 p.2.1 p.2.2))) ∪
    (univ : Finset (L×Fin 3)).image (fun p=>infinityBlock D p.1 p.2)

theorem skolemBlocks_cases {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) {T : Finset (Option (Q×Fin 3))}
    (hT : T∈skolemBlocks D) :
    (∃ l,T=finiteBlock (verticalBlock (D.low l))) ∨
      (∃ a b : Q,∃ j : Fin 3,a≠b ∧ T=finiteBlock (ordinaryBlock D.op a b j)) ∨
      ∃ l j,T=infinityBlock D l j := by
  classical
  rcases Finset.mem_union.mp hT with h|h
  · rcases Finset.mem_union.mp h with h|h
    · obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp h
      exact Or.inl ⟨l,rfl⟩
    · obtain ⟨⟨a,b,j⟩,hp,rfl⟩ := Finset.mem_image.mp h
      exact Or.inr (Or.inl ⟨a,b,j,(Finset.mem_filter.mp hp).2,rfl⟩)
  · obtain ⟨⟨l,j⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact Or.inr (Or.inr ⟨l,j,rfl⟩)

theorem skolem_vertical_mem {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (l : L) :
    finiteBlock (verticalBlock (D.low l))∈skolemBlocks D :=
  Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,rfl⟩))

theorem skolem_ordinary_mem {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (a b : Q) (j : Fin 3) (hab : a≠b) :
    finiteBlock (ordinaryBlock D.op a b j)∈skolemBlocks D :=
  Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨(a,b,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,hab⟩,rfl⟩))

theorem skolem_infinity_mem {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (l : L) (j : Fin 3) :
    infinityBlock D l j∈skolemBlocks D :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(l,j),Finset.mem_univ _,rfl⟩)

theorem skolemBlock_card {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (T : Finset (Option (Q×Fin 3))) (hT : T∈skolemBlocks D) :
    T.card=3 := by
  rcases skolemBlocks_cases D hT with ⟨l,rfl⟩|⟨a,b,j,hab,rfl⟩|⟨l,j,rfl⟩
  · rw [finiteBlock_card,verticalBlock_card]
  · rw [finiteBlock_card,ordinaryBlock_card D.op a b hab j]
  · exact infinityBlock_card D l j

/-- Two points in the same layer can only meet in the ordinary block. -/
theorem skolem_same_pair {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) {T : Finset (Option (Q×Fin 3))}
    (hT : T∈skolemBlocks D) {x y : Q} {i : Fin 3} (hne : x≠y)
    (hx : some (x,i)∈T) (hy : some (y,i)∈T) :
    T=finiteBlock (ordinaryBlock D.op x y i) := by
  rcases skolemBlocks_cases D hT with ⟨l,rfl⟩|⟨a,b,j,_,rfl⟩|⟨l,j,rfl⟩
  · rw [finiteBlock_mem,verticalBlock_mem] at hx hy
    exact False.elim (hne (hx.trans hy.symm))
  · rw [finiteBlock_mem] at hx hy
    obtain ⟨hj,h⟩ := ordinary_same_pair D.op hne hx hy
    subst j
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · subst x
      subst y
      rfl
    · subst x
      subst y
      rw [ordinaryBlock_swap D.op D.comm a b i]
  · rw [infinityBlock_mem] at hx hy
    have hn := layerNext_ne j
    rcases hx with ⟨hx,hxj⟩|⟨hx,hxj⟩ <;>
      rcases hy with ⟨hy,hyj⟩|⟨hy,hyj⟩
    · exact False.elim (hne (hx.trans hy.symm))
    · exact False.elim (hn (hyj.symm.trans hxj))
    · exact False.elim (hn (hxj.symm.trans hyj))
    · exact False.elim (hne (hx.trans hy.symm))

end ReflectedRepair

#print axioms ReflectedRepair.layerPrev_next
#print axioms ReflectedRepair.layerNext_prev
#print axioms ReflectedRepair.finiteBlock_mem
#print axioms ReflectedRepair.none_not_mem_finiteBlock
#print axioms ReflectedRepair.finiteBlock_card
#print axioms ReflectedRepair.infinityBlock_card
#print axioms ReflectedRepair.infinityBlock_mem
#print axioms ReflectedRepair.skolemBlocks_cases
#print axioms ReflectedRepair.skolemBlock_card
#print axioms ReflectedRepair.skolem_same_pair


namespace ReflectedRepair

def diagonalBlock {Q L : Type*} [DecidableEq Q] (D : HalfQuasigroup Q L)
    (x : Q) (i : Fin 3) : Finset (Option (Q×Fin 3)) :=
  if x=D.low (D.base x) then finiteBlock (verticalBlock x)
  else infinityBlock D (D.base x) i

def extraPointBlock {Q L : Type*} [DecidableEq Q] (D : HalfQuasigroup Q L)
    (x : Q) (i : Fin 3) : Finset (Option (Q×Fin 3)) :=
  infinityBlock D (D.base x) (if x=D.low (D.base x) then layerPrev i else i)

theorem skolem_next_pair {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) {T : Finset (Option (Q×Fin 3))}
    (hT : T∈skolemBlocks D) {x y : Q} {i : Fin 3}
    (hx : some (x,i)∈T) (hy : some (y,layerNext i)∈T) :
    (y=D.op x x ∧ T=diagonalBlock D x i) ∨
      ∃ z,z≠x ∧ D.op x z=y ∧ T=finiteBlock (ordinaryBlock D.op x z i) := by
  rcases skolemBlocks_cases D hT with ⟨l,rfl⟩|⟨a,b,j,hab,rfl⟩|⟨l,j,rfl⟩
  · rw [finiteBlock_mem,verticalBlock_mem] at hx hy
    subst x
    subst y
    left
    simp [diagonalBlock,D.diagonal,D.base_low]
  · rw [finiteBlock_mem] at hx hy
    obtain ⟨hj,h⟩ := ordinary_next_pair D.op hx hy
    subst j
    rcases h with ⟨hx,hy⟩|⟨hx,hy⟩
    · subst x
      exact Or.inr ⟨b,hab.symm,hy.symm,rfl⟩
    · subst x
      exact Or.inr ⟨a,hab,(D.comm b a).trans hy.symm,
        congrArg finiteBlock (ordinaryBlock_swap D.op D.comm a b i)⟩
  · rw [infinityBlock_mem] at hx hy
    rcases hx with ⟨hx,hij⟩|⟨hx,hij⟩
    · subst j
      rcases hy with ⟨_,hyj⟩|⟨hy,_⟩
      · exact False.elim (layerNext_ne i hyj)
      · subst x
        subst y
        left
        have hn : D.high l≠D.low l := (D.disjoint l l).symm
        simp [D.diagonal,D.base_high,diagonalBlock,hn]
    · subst i
      rcases hy with ⟨_,hyj⟩|⟨_,hyj⟩
      · exact False.elim (layerNext_twice_ne j hyj)
      · exact False.elim (layerNext_ne (layerNext j) hyj)

theorem skolem_extra_pair {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) {T : Finset (Option (Q×Fin 3))}
    (hT : T∈skolemBlocks D) {x : Q} {i : Fin 3}
    (hn : none∈T) (hx : some (x,i)∈T) :
    T=extraPointBlock D x i := by
  rcases skolemBlocks_cases D hT with ⟨l,rfl⟩|⟨a,b,j,_,rfl⟩|⟨l,j,rfl⟩
  · exact False.elim (none_not_mem_finiteBlock _ hn)
  · exact False.elim (none_not_mem_finiteBlock _ hn)
  · rw [infinityBlock_mem] at hx
    rcases hx with ⟨hx,hij⟩|⟨hx,hij⟩
    · subst x
      subst i
      have he : D.high l≠D.low l := (D.disjoint l l).symm
      simp [extraPointBlock,D.base_high,he]
    · subst x
      subst i
      simp [extraPointBlock,D.base_low,layerPrev_next]

theorem skolem_diagonal_cover {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (x : Q) (i : Fin 3) :
    diagonalBlock D x i∈skolemBlocks D ∧
      some (x,i)∈diagonalBlock D x i ∧
      some (D.op x x,layerNext i)∈diagonalBlock D x i := by
  rcases D.halves x with hx|hx
  · rw [diagonalBlock,ite_eq_left hx]
    refine ⟨?_,?_,?_⟩
    · have h := skolem_vertical_mem D (D.base x)
      rw [← hx] at h
      exact h
    · rw [finiteBlock_mem,verticalBlock_mem]
    · rw [finiteBlock_mem,verticalBlock_mem,D.diagonal]
      exact hx.symm
  · have hn : x≠D.low (D.base x) := by
      intro he
      exact D.disjoint (D.base x) (D.base x) (he.symm.trans hx)
    rw [diagonalBlock,ite_eq_right hn,D.diagonal]
    exact ⟨skolem_infinity_mem D (D.base x) i,
      (infinityBlock_mem D (D.base x) i i x).mpr (Or.inl ⟨hx,rfl⟩),
      (infinityBlock_mem D (D.base x) i (layerNext i) _).mpr (Or.inr ⟨rfl,rfl⟩)⟩

theorem skolem_extra_cover {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) (x : Q) (i : Fin 3) :
    extraPointBlock D x i∈skolemBlocks D ∧
      none∈extraPointBlock D x i ∧ some (x,i)∈extraPointBlock D x i := by
  rcases D.halves x with hx|hx
  · rw [extraPointBlock,ite_eq_left hx]
    exact ⟨skolem_infinity_mem D _ _,by simp [infinityBlock],
      (infinityBlock_mem D _ _ _ _).mpr (Or.inr ⟨hx,(layerNext_prev i).symm⟩)⟩
  · have hn : x≠D.low (D.base x) := by
      intro he
      exact D.disjoint (D.base x) (D.base x) (he.symm.trans hx)
    rw [extraPointBlock,ite_eq_right hn]
    exact ⟨skolem_infinity_mem D _ _,by simp [infinityBlock],
      (infinityBlock_mem D _ _ _ _).mpr (Or.inl ⟨hx,rfl⟩)⟩

theorem skolem_pair_unique {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) :
    ∀ T∈skolemBlocks D,∀ U∈skolemBlocks D,∀ x y : Option (Q×Fin 3),x≠y →
      x∈T→y∈T→x∈U→y∈U→T=U := by
  have next_unique (T U : Finset (Option (Q×Fin 3))) (hT : T∈skolemBlocks D)
      (hU : U∈skolemBlocks D) (x y : Q) (i : Fin 3)
      (hx : some (x,i)∈T) (hy : some (y,layerNext i)∈T)
      (hx' : some (x,i)∈U) (hy' : some (y,layerNext i)∈U) : T=U := by
    rcases skolem_next_pair D hT hx hy with ⟨hy,hT'⟩|⟨z,hz,hz',hT'⟩
    · rcases skolem_next_pair D hU hx' hy' with ⟨_,hU'⟩|⟨z,hz,hz',hU'⟩
      · exact hT'.trans hU'.symm
      · exact False.elim (hz ((D.bij x).1 (hz'.trans hy)))
    · rcases skolem_next_pair D hU hx' hy' with ⟨hy,hU'⟩|⟨w,_,hw',hU'⟩
      · exact False.elim (hz ((D.bij x).1 (hz'.trans hy)))
      · have he : z=w := (D.bij x).1 (hz'.trans hw'.symm)
        rw [hT',hU',he]
  intro T hT U hU x y hne hx hy hx' hy'
  rcases x with _|⟨x,i⟩ <;> rcases y with _|⟨y,j⟩
  · exact False.elim (hne rfl)
  · exact (skolem_extra_pair D hT hx hy).trans (skolem_extra_pair D hU hx' hy').symm
  · exact (skolem_extra_pair D hT hy hx).trans (skolem_extra_pair D hU hy' hx').symm
  · by_cases hij : i=j
    · subst j
      have hxy : x≠y := fun he=>hne (congrArg some (Prod.ext he rfl))
      exact (skolem_same_pair D hT hxy hx hy).trans (skolem_same_pair D hU hxy hx' hy').symm
    · rcases layerNext_orientation i j hij with rfl|hi
      · exact next_unique T U hT hU x y i hx hy hx' hy'
      · subst i
        exact next_unique T U hT hU y x j hy hx hy' hx'

theorem skolem_pair_cover {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) :
    ∀ x y : Option (Q×Fin 3),x≠y → ∃ T∈skolemBlocks D,x∈T ∧ y∈T := by
  have next_cover (x y : Q) (i : Fin 3) :
      ∃ T∈skolemBlocks D,some (x,i)∈T ∧ some (y,layerNext i)∈T := by
    obtain ⟨z,hz⟩ := (D.bij x).2 y
    by_cases h : z=x
    · subst z
      subst y
      exact ⟨diagonalBlock D x i,skolem_diagonal_cover D x i⟩
    · exact ⟨finiteBlock (ordinaryBlock D.op x z i),skolem_ordinary_mem D x z i (fun he=>h he.symm),
        by simp [ordinaryBlock],by simp [ordinaryBlock,hz]⟩
  intro x y hne
  rcases x with _|⟨x,i⟩ <;> rcases y with _|⟨y,j⟩
  · exact False.elim (hne rfl)
  · exact ⟨extraPointBlock D y j,skolem_extra_cover D y j⟩
  · have h := skolem_extra_cover D x i
    exact ⟨extraPointBlock D x i,h.1,h.2.2,h.2.1⟩
  · by_cases hij : i=j
    · subst j
      have hxy : x≠y := fun he=>hne (congrArg some (Prod.ext he rfl))
      exact ⟨finiteBlock (ordinaryBlock D.op x y i),skolem_ordinary_mem D x y i hxy,
        by simp [ordinaryBlock],by simp [ordinaryBlock]⟩
    · rcases layerNext_orientation i j hij with rfl|hi
      · exact next_cover x y i
      · subst i
        obtain ⟨T,hT,hy,hx⟩ := next_cover y x j
        exact ⟨T,hT,hx,hy⟩

def skolemDesign {Q L : Type*} [Fintype Q] [Fintype L] [DecidableEq Q]
    (D : HalfQuasigroup Q L) : SteinerDesign (Option (Q×Fin 3)) :=
  ⟨skolemBlocks D,skolemBlock_card D,skolem_pair_unique D,skolem_pair_cover D⟩

end ReflectedRepair

#print axioms ReflectedRepair.skolem_next_pair
#print axioms ReflectedRepair.skolem_extra_pair
#print axioms ReflectedRepair.skolem_diagonal_cover
#print axioms ReflectedRepair.skolem_extra_cover
#print axioms ReflectedRepair.skolem_pair_unique
#print axioms ReflectedRepair.skolem_pair_cover
#print axioms ReflectedRepair.skolemDesign


namespace ReflectedRepair

/-- Two consecutive halves of an even cyclic row alphabet. -/
def evenLow (m : ℕ) (l : Fin m) : Fin (2*m) :=
  ⟨l.val,by have := l.isLt; omega⟩
def evenHigh (m : ℕ) (l : Fin m) : Fin (2*m) :=
  ⟨m+l.val,by have := l.isLt; omega⟩
def evenBase (m : ℕ) (x : Fin (2*m)) : Fin m :=
  ⟨if x.val < m then x.val else x.val-m,by have := x.isLt; split <;> omega⟩

theorem evenBase_low (m : ℕ) (l : Fin m) :
    evenBase m (evenLow m l)=l := by
  apply Fin.ext
  have := l.isLt
  simp [evenBase,evenLow,this]

theorem evenBase_high (m : ℕ) (l : Fin m) :
    evenBase m (evenHigh m l)=l := by
  apply Fin.ext
  change (if m+l.val < m then m+l.val else m+l.val-m)=l.val
  have hn : ¬m+l.val < m := by omega
  rw [ite_eq_right hn] <;> omega

theorem even_halves_disjoint (m : ℕ) (l k : Fin m) :
    evenLow m l≠evenHigh m k := by
  intro h
  have h' := congrArg Fin.val h
  have := l.isLt
  simp only [evenLow,evenHigh] at h'
  omega

theorem even_halves (m : ℕ) (x : Fin (2*m)) :
    x=evenLow m (evenBase m x) ∨ x=evenHigh m (evenBase m x) := by
  have := x.isLt
  by_cases h : x.val < m
  · left
    apply Fin.ext
    simp [evenLow,evenBase,h]
  · right
    apply Fin.ext
    simp only [evenHigh,evenBase,ite_eq_right h]
    omega

/-- Wrapped addition; using a single subtraction keeps the proof
within elementary integer arithmetic. -/
def evenSum (m : ℕ) (a b : Fin (2*m)) : Fin (2*m) :=
  ⟨if a.val+b.val<2*m then a.val+b.val else a.val+b.val-2*m,by
    have := a.isLt
    have := b.isLt
    split <;> omega⟩

theorem evenSum_comm (m : ℕ) (a b : Fin (2*m)) : evenSum m a b=evenSum m b a := by
  apply Fin.ext
  simp only [evenSum]
  rw [Nat.add_comm a.val b.val]

theorem evenSum_bijective (m : ℕ) (a : Fin (2*m)) :
    Function.Bijective (evenSum m a) := by
  constructor
  · intro b c h
    apply Fin.ext
    have h' := congrArg Fin.val h
    have := a.isLt
    have := b.isLt
    have := c.isLt
    simp only [evenSum] at h'
    split_ifs at h' <;> omega
  · intro y
    let b : Fin (2*m) := ⟨if a.val≤y.val then y.val-a.val else 2*m+y.val-a.val,by
      have := a.isLt
      have := y.isLt
      split <;> omega⟩
    refine ⟨b,?_⟩
    apply Fin.ext
    have := a.isLt
    have := y.isLt
    simp only [evenSum,b]
    split_ifs <;> omega

/-- Stable parity partition: evens map to the lower half, odds to the
upper half. Its inverse doubles within the chosen half. -/
def halfShuffle (m : ℕ) (x : Fin (2*m)) : Fin (2*m) :=
  ⟨if x.val%2=0 then x.val/2 else m+x.val/2,by
    have := x.isLt
    split <;> omega⟩

theorem halfShuffle_bijective (m : ℕ) :
    Function.Bijective (halfShuffle m) := by
  constructor
  · intro a b h
    apply Fin.ext
    have h' := congrArg Fin.val h
    have := a.isLt
    have := b.isLt
    simp only [halfShuffle] at h'
    split_ifs at h' <;> omega
  · intro y
    let x : Fin (2*m) := ⟨if y.val < m then 2*y.val else 2*(y.val-m)+1,by
      have := y.isLt
      split <;> omega⟩
    refine ⟨x,?_⟩
    apply Fin.ext
    have := y.isLt
    simp only [halfShuffle,x]
    split_ifs <;> omega

def evenAverage (m : ℕ) (a b : Fin (2*m)) : Fin (2*m) :=
  halfShuffle m (evenSum m a b)

theorem evenAverage_comm (m : ℕ) (a b : Fin (2*m)) :
    evenAverage m a b=evenAverage m b a := by
  unfold evenAverage
  rw [evenSum_comm m a b]

theorem evenAverage_diagonal (m : ℕ) (a : Fin (2*m)) :
    evenAverage m a a=evenLow m (evenBase m a) := by
  apply Fin.ext
  have := a.isLt
  simp only [evenAverage,halfShuffle,evenSum,evenLow,evenBase]
  split_ifs <;> omega

theorem evenAverage_bijective (m : ℕ) (a : Fin (2*m)) :
    Function.Bijective (evenAverage m a) :=
  (halfShuffle_bijective m).comp (evenSum_bijective m a)

def evenCyclicHalfQuasigroup (m : ℕ) : HalfQuasigroup (Fin (2*m)) (Fin m) :=
  ⟨evenLow m,evenHigh m,evenBase m,evenAverage m,evenBase_low m,evenBase_high m,
    even_halves_disjoint m,even_halves m,evenAverage_comm m,evenAverage_diagonal m,
    evenAverage_bijective m⟩

/-- Explicit triple design on 6m+1 points, including the singleton
when m=0. No classical existence theorem enters the interface. -/
def evenCyclicSkolem (m : ℕ) : SteinerDesign (Option (Fin (2*m)×Fin 3)) :=
  skolemDesign (evenCyclicHalfQuasigroup m)

end ReflectedRepair

#print axioms ReflectedRepair.evenBase_low
#print axioms ReflectedRepair.evenBase_high
#print axioms ReflectedRepair.even_halves_disjoint
#print axioms ReflectedRepair.even_halves
#print axioms ReflectedRepair.evenSum_comm
#print axioms ReflectedRepair.evenSum_bijective
#print axioms ReflectedRepair.halfShuffle_bijective
#print axioms ReflectedRepair.evenAverage_comm
#print axioms ReflectedRepair.evenAverage_diagonal
#print axioms ReflectedRepair.evenAverage_bijective
#print axioms ReflectedRepair.evenCyclicHalfQuasigroup
#print axioms ReflectedRepair.evenCyclicSkolem


namespace ReflectedRepair

/-- Relabel a design along a bijection without changing any incidences. -/
def relabelSteiner {α β : Type*} [DecidableEq α] [DecidableEq β]
    (D : SteinerDesign α) (e : α ≃ β) : SteinerDesign β where
  blocks := D.blocks.image (fun T=>T.map e.toEmbedding)
  card_three := by
    intro T hT
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.card_map,D.card_three S hS]
  pair_unique := by
    intro T hT U hU x y hxy hx hy hx' hy'
    obtain ⟨S,hS,rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hU
    have hm (B : Finset α) (z : β) : z∈B.map e.toEmbedding ↔ e.symm z∈B := by
      constructor
      · intro h
        obtain ⟨a,ha,he⟩ := Finset.mem_map.mp h
        have he' : e a=z := he
        simpa [←he'] using ha
      · intro h
        exact Finset.mem_map.mpr ⟨e.symm z,h,e.apply_symm_apply z⟩
    have hne : e.symm x≠e.symm y := fun h=>hxy (e.symm.injective h)
    rw [D.pair_unique S hS V hV (e.symm x) (e.symm y) hne
      ((hm S x).mp hx) ((hm S y).mp hy) ((hm V x).mp hx') ((hm V y).mp hy')]
  pair_cover := by
    intro x y hxy
    obtain ⟨T,hT,hx,hy⟩ := D.pair_cover (e.symm x) (e.symm y)
      (fun h=>hxy (e.symm.injective h))
    refine ⟨T.map e.toEmbedding,Finset.mem_image.mpr ⟨T,hT,rfl⟩,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨e.symm x,hx,e.apply_symm_apply x⟩
    · exact Finset.mem_map.mpr ⟨e.symm y,hy,e.apply_symm_apply y⟩

/-- Construct the designs from the two explicit cyclic families,
rather than importing an existence statement. -/
theorem steiner_fin_exists (n : ℕ) (hn : n%6=1 ∨ n%6=3) :
    Nonempty (SteinerDesign (Fin n)) := by
  let m := n/6
  rcases hn with h|h
  · have hn : 6*m+1=n := by dsimp [m]; omega
    have hc : Fintype.card (Option (Fin (2*m)×Fin 3))=n := by
      simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
      omega
    exact ⟨relabelSteiner (evenCyclicSkolem m)
      ((Fintype.equivFin _).trans (finCongr hc))⟩
  · let : NeZero (2*m+1) := ⟨by omega⟩
    have hn : 6*m+3=n := by dsimp [m]; omega
    have hc : Fintype.card (ZMod (2*m+1)×Fin 3)=n := by
      simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card]
      omega
    exact ⟨relabelSteiner (oddCyclicBose m)
      ((Fintype.equivFin _).trans (finCongr hc))⟩

/-- The next admissible order is at most three larger. Deleting the
extra vertices pays exactly the residue correction of the upper bound. -/
def nextSteinerOrder (k : ℕ) : ℕ :=
  if k%6=0 ∨ k%6=2 then k+1
  else if k%6=4 then k+3
  else if k%6=5 then k+2
  else k

theorem nextSteinerOrder_budget (k : ℕ) :
    k≤nextSteinerOrder k ∧
    (nextSteinerOrder k%6=1 ∨ nextSteinerOrder k%6=3) ∧
    tripleDegreeCap k≤(nextSteinerOrder k-1)/2-(nextSteinerOrder k-k) := by
  unfold nextSteinerOrder tripleDegreeCap
  split_ifs <;> omega

/-- A design restricted to exactly k vertices with its degree lower
bound matching the universal residue cap. -/
theorem restrictedSteiner_all_k (k : ℕ) :
    ∃ (n : ℕ) (D : SteinerDesign (Fin n)) (R : Finset (Fin n)),
      Fintype.card {x : Fin n // x∉R}=k ∧
      ∀ i : {x : Fin n // x∉R},tripleDegree (restrictedTriple D.blocks R) i≥tripleDegreeCap k := by
  classical
  let n := nextSteinerOrder k
  have hb := nextSteinerOrder_budget k
  change k≤n ∧ (n%6=1 ∨ n%6=3) ∧ tripleDegreeCap k≤(n-1)/2-(n-k) at hb
  obtain ⟨D⟩ := steiner_fin_exists n hb.2.1
  have hcard : n-k≤(univ : Finset (Fin n)).card := by simp
  obtain ⟨R,_,hR⟩ := Finset.exists_subset_card_eq hcard
  refine ⟨n,D,R,?_,?_⟩
  · rw [restrictedTriple_vertex_card,Fintype.card_fin,hR]
    omega
  · intro i
    have h := restrictedTriple_degree_lower D R i
    rw [Fintype.card_fin,hR] at h
    exact hb.2.2.trans h

end ReflectedRepair

#print axioms ReflectedRepair.relabelSteiner
#print axioms ReflectedRepair.steiner_fin_exists
#print axioms ReflectedRepair.nextSteinerOrder_budget
#print axioms ReflectedRepair.restrictedSteiner_all_k


namespace ReflectedRepair

/-- Lift the degree obstruction all the way to the integer repair
problem, with a portable original optimal retained set. -/
theorem tripleGraph_sharp_witness {α ι : Type*} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (triple : ι→Finset α)
    (ht : ∀ P,(triple P).card=3)
    (hlin : ∀ P Q,P≠Q→(triple P∩triple Q).card≤1)
    (d : ℕ) (hdpos : 1≤d) (hdeg : ∀ i,d≤tripleDegree triple i) :
    ∃ A I J : Finset ℤ,
      Sidon (↑A : Set ℤ) ∧ I⊆A ∧ J⊆A ∧ I.card=Fintype.card α ∧
      (∀ i∈(↑A : Set ℤ),Sidon (insert (0-i) (↑A : Set ℤ))) ∧
      (∀ i∈(↑A : Set ℤ),0-i∉(↑A : Set ℤ)) ∧
      Sidon (repaired 0 (↑I : Set ℤ) (↑J : Set ℤ)) ∧
      (∀ J' : Finset ℤ,J'⊆A→Sidon (repaired 0 (↑I : Set ℤ) (↑J' : Set ℤ))→J'.card≤J.card) ∧
      ∀ J' : Finset ℤ,J'⊆A→Sidon (repaired 0 (↑I : Set ℤ) (↑J' : Set ℤ))→
        (I∩J').Nonempty→J'.card+(d-1)≤J.card := by
  classical
  let f := tripleEncode triple
  have hf : Function.Injective f := tripleEncode_injective triple ht hlin
  let A : Finset ℤ := univ.image f
  let I : Finset ℤ := univ.image (fun i : α=>f (.inl i))
  let K : Finset (α⊕ι) := (univ : Finset ι).image Sum.inr
  let J : Finset ℤ := K.image f
  have hAset : (↑A : Set ℤ)=Set.range f := by ext x; simp [A]
  have hIset : (↑I : Set ℤ)=Set.range (fun i : α=>f (.inl i)) := by ext x; simp [I]
  have hjset : (↑J : Set ℤ)=f '' (↑K : Set (α⊕ι)) := by
    simp [J]
  have hKcard : K.card=Fintype.card ι := by
    unfold K
    rw [Finset.card_image_of_injective _ (fun _ _ h=>Sum.inr.inj h),Finset.card_univ]
  have hJcard : J.card=Fintype.card ι := by
    rw [show J=K.image f from rfl,Finset.card_image_of_injective _ hf,hKcard]
  have hIcard : I.card=Fintype.card α := by
    unfold I
    rw [Finset.card_image_of_injective _ (fun _ _ h=>Sum.inl.inj (hf h)),Finset.card_univ]
  have hI : I⊆A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨.inl i,Finset.mem_univ _,rfl⟩
  have hJ : J⊆A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hs : ∀ i∈(↑A : Set ℤ),Sidon (insert (0-i) (↑A : Set ℤ)) := by
    rw [hAset]
    rintro _ ⟨p,rfl⟩
    simpa [f] using tripleEncode_single_safe triple ht hlin p
  have hn : ∀ i∈(↑A : Set ℤ),0-i∉(↑A : Set ℤ) := by
    rw [hAset]
    rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
    exact tripleEncode_neg_disjoint triple ht hlin p q (by simpa [f] using hq.symm)
  have hrep : Sidon (repaired 0 (↑I : Set ℤ) (↑J : Set ℤ)) := by
    rw [hIset,hjset]
    apply (tripleGraph_repair_iff triple ht hlin K).mpr
    have hnone (i : α) : Sum.inl i∉K := by simp [K]
    exact ⟨fun i _ hi _=>False.elim (hnone i hi),fun _ i _ hi=>False.elim (hnone i hi)⟩
  have lift (J' : Finset ℤ) (hsub : J'⊆A)
      (hR : Sidon (repaired 0 (↑I : Set ℤ) (↑J' : Set ℤ))) :
      ∃ K' : Finset (α⊕ι),K'.image f=J' ∧
        Sidon (repaired 0 (Set.range (fun i : α=>f (.inl i))) (f '' (↑K' : Set (α⊕ι)))) ∧
        ((univ\K').image f).card+J'.card=Fintype.card α+Fintype.card ι := by
    let K' : Finset (α⊕ι) := univ.filter (fun z=>f z∈J')
    have hi : K'.image f=J' := by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp hz).2
      · intro hx
        obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp (hsub hx)
        exact Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩,rfl⟩
    have hc : K'.card=J'.card := by rw [←hi,Finset.card_image_of_injective _ hf]
    have hsum : ((univ\K').image f).card+J'.card=Fintype.card α+Fintype.card ι := by
      rw [Finset.card_image_of_injective _ hf,←hc,
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ,Fintype.card_sum]
    refine ⟨K',hi,?_,hsum⟩
    rw [←hIset,←Finset.coe_image,hi]
    exact hR
  refine ⟨A,I,J,by rw [hAset]; exact tripleEncode_sidon triple ht hlin,
    hI,hJ,hIcard,hs,hn,hrep,?_,?_⟩
  · intro J' hsub hR
    obtain ⟨K',_,hR',hsum⟩ := lift J' hsub hR
    have h := tripleGraph_optimum_lower triple ht hlin (fun i=>hdpos.trans (hdeg i)) K' hR'
    change Fintype.card α≤((univ\K').image f).card at h
    omega
  · intro J' hsub hR hkeep
    obtain ⟨K',he,hR',hsum⟩ := lift J' hsub hR
    obtain ⟨x,hx⟩ := hkeep
    obtain ⟨hxI,hxJ⟩ := Finset.mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hxI
    rw [←he] at hxJ
    obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp hxJ
    have hz'' : z=Sum.inl i := hf hz'
    subst z
    have h := tripleGraph_survivor_lower triple ht hlin K' i hz hR'
    change Fintype.card α-1+tripleDegree triple i≤((univ\K').image f).card at h
    have hd := hdeg i
    let : Nonempty α := ⟨i⟩
    have hp : 0<Fintype.card α := Fintype.card_pos
    omega

/-- The residue-sharp survivor tariff is attained by real integer
Sidon sets for every k at least five. Combined with
repair_keep_one_cap this is the exact universal surcharge. -/
theorem repair_keep_one_cap_sharp (k : ℕ) (hk : 5≤k) :
    ∃ A I J : Finset ℤ,
      Sidon (↑A : Set ℤ) ∧ I⊆A ∧ J⊆A ∧ I.card=k ∧
      (∀ i∈(↑A : Set ℤ),Sidon (insert (0-i) (↑A : Set ℤ))) ∧
      (∀ i∈(↑A : Set ℤ),0-i∉(↑A : Set ℤ)) ∧
      Sidon (repaired 0 (↑I : Set ℤ) (↑J : Set ℤ)) ∧
      (∀ J' : Finset ℤ,J'⊆A→Sidon (repaired 0 (↑I : Set ℤ) (↑J' : Set ℤ))→J'.card≤J.card) ∧
      ∀ J' : Finset ℤ,J'⊆A→Sidon (repaired 0 (↑I : Set ℤ) (↑J' : Set ℤ))→
        (I∩J').Nonempty→J'.card+(tripleDegreeCap k-1)≤J.card := by
  classical
  obtain ⟨n,D,R,hk',hdeg⟩ := restrictedSteiner_all_k k
  have hpos : 1≤tripleDegreeCap k := by unfold tripleDegreeCap; split_ifs <;> omega
  simpa only [hk'] using tripleGraph_sharp_witness (restrictedTriple D.blocks R)
    (restrictedTriple_card D R) (restrictedTriple_linear D R) (tripleDegreeCap k) hpos hdeg

end ReflectedRepair

#print axioms ReflectedRepair.tripleGraph_sharp_witness
#print axioms ReflectedRepair.repair_keep_one_cap_sharp
