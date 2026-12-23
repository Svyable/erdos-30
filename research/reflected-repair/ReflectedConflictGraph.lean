import ReflectedGraph

namespace ReflectedRepair

/-- Conflict edges on old marks: retained mirror partners form a clique,
and every pure new-pair sum creates conflicts at matching old-pair sums. -/
def repairConflict (t : ℤ) (I : Set ℤ) (p q : ℤ) : Prop :=
  p≠q ∧ ((p∈I ∧ q∈I) ∨
    ∃ i∈I, ∃ k∈I, (t-i)+(t-k)=p+q)

theorem repairConflict_symm (t : ℤ) (I : Set ℤ) (p q : ℤ) :
    repairConflict t I p q ↔ repairConflict t I q p := by
  unfold repairConflict
  rw [ne_comm,and_comm (a := p∈I),add_comm p q]

/-- The global single-reflection safety premise eliminates loops:
two prescribed reflections cannot sum to twice any old mark.
Reflect the proposed equation through the old mark instead. -/
theorem repair_cross_no_loop (t : ℤ) {A I : Set ℤ}
    (hI : I ⊆ A)
    (hsafe : ∀ i∈A, Sidon (insert (t-i) A))
    (hdisj : ∀ i∈A,t-i∉A)
    {i k p : ℤ} (hi : i∈I) (hk : k∈I) (hp : p∈A) :
    (t-i)+(t-k)≠p+p := by
  intro he
  have hm := hsafe p hp (a := t-p) (b := t-p) (c := i) (d := k)
    (Set.mem_insert_iff.mpr (Or.inl rfl)) (Set.mem_insert_iff.mpr (Or.inl rfl))
    (Set.mem_insert_iff.mpr (Or.inr (hI hi))) (Set.mem_insert_iff.mpr (Or.inr (hI hk)))
    (by omega)
  rcases hm with ⟨h,_⟩ | ⟨h,_⟩
  · exact hdisj p hp (h.symm ▸ hI hi)
  · exact hdisj p hp (h.symm ▸ hI hk)

/-- Every globally safe reflected-repair instance has precisely a
simple graph obstruction, not just a hypergraph relaxation. -/
theorem repair_iff_conflict_free (t : ℤ) {A I J : Set ℤ}
    (hA : Sidon A) (hI : I⊆A) (hJ : J⊆A)
    (hsafe : ∀ i∈A, Sidon (insert (t-i) A))
    (hdisj : ∀ i∈A,t-i∉A) :
    Sidon (repaired t I J) ↔ ∀ p∈J,∀ q∈J, ¬ repairConflict t I p q := by
  rw [repair_iff t hA hI hJ hsafe hdisj]
  constructor
  · rintro ⟨hcap,hcross⟩ p hp q hq ⟨hne,hedge⟩
    rcases hedge with ⟨hi,hk⟩ | ⟨i,hi,k,hk,he⟩
    · exact hne (hcap p hi hp q hk hq)
    · exact hcross i hi k hk p hp q hq he
  · intro h
    constructor
    · intro i hi hiJ k hk hkJ
      by_contra hne
      exact h i hiJ k hkJ ⟨hne,Or.inl ⟨hi,hk⟩⟩
    · intro i hi k hk p hp q hq he
      by_cases hpq : p=q
      · subst q
        exact repair_cross_no_loop t hI hsafe hdisj hi hk (hJ hp) he
      · exact h p hp q hq ⟨hpq,Or.inr ⟨i,hi,k,hk,he⟩⟩

/-- Exact reverse reduction, for arbitrary globally safe instances:
deleting marks to repair is equivalent to a vertex cover of the
simple conflict graph restricted to the old set. -/
theorem repair_iff_vertex_cover (t : ℤ) {A I : Set ℤ} (C : Set ℤ)
    (hA : Sidon A) (hI : I⊆A)
    (hsafe : ∀ i∈A, Sidon (insert (t-i) A))
    (hdisj : ∀ i∈A,t-i∉A) :
    Sidon (repaired t I (A \ C)) ↔
      ∀ p∈A,∀ q∈A, repairConflict t I p q → p∈C ∨ q∈C := by
  have hJ : A \ C ⊆ A := fun _ h => h.1
  rw [repair_iff_conflict_free t hA hI hJ hsafe hdisj]
  constructor
  · intro h p hp q hq he
    by_contra hn
    push Not at hn
    exact h p ⟨hp,hn.1⟩ q ⟨hq,hn.2⟩ he
  · intro h p hp q hq he
    rcases h p hp.1 q hq.1 he with h' | h'
    · exact hp.2 h'
    · exact hq.2 h'

end ReflectedRepair

#print axioms ReflectedRepair.repairConflict_symm
#print axioms ReflectedRepair.repair_cross_no_loop
#print axioms ReflectedRepair.repair_iff_conflict_free
#print axioms ReflectedRepair.repair_iff_vertex_cover
