import EndpointReflection

/-! Finite reflection capacity. The exact fiber energy and the missing-slot
bound include empty blocks. No asymptotic estimate is encoded here. -/

open scoped BigOperators

namespace SidonEndpointReflection

def equalImagePairs {α β : Type*} [DecidableEq β]
    (f : α → β) (T : Finset α) : Finset (α × α) :=
  (T ×ˢ T).filter (fun p => f p.1 = f p.2)

def offDiagonal {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (T : Finset α) : Finset (α × α) :=
  (equalImagePairs f T).filter (fun p => p.1 ≠ p.2)

theorem equalImagePairs_card {α β : Type*} [DecidableEq β]
    (f : α → β) (T : Finset α) (J : Finset β)
    (hJ : ∀ t ∈ T, f t ∈ J) :
    (equalImagePairs f T).card =
      ∑ x ∈ J, (T.filter (fun t => f t = x)).card ^ 2 := by
  classical
  have hp : ∀ p ∈ equalImagePairs f T, f p.1 ∈ J := by
    intro p hp
    exact hJ p.1 (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := J)
    (fun p h => hp p h)]
  apply Finset.sum_congr rfl
  intro x _
  have h : ((equalImagePairs f T).filter (fun p => f p.1 = x)) =
      (T.filter (fun t => f t = x)) ×ˢ (T.filter (fun t => f t = x)) := by
    ext p
    simp only [equalImagePairs, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hx⟩
      exact ⟨⟨ha, hx⟩, ⟨hb, hab.symm.trans hx⟩⟩
    · rintro ⟨⟨ha, hx⟩, ⟨hb, hy⟩⟩
      exact ⟨⟨⟨ha, hb⟩, hx.trans hy.symm⟩, hx⟩
  rw [h, Finset.card_product, pow_two]

theorem diagonal_plus_offDiagonal {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (T : Finset α) :
    (equalImagePairs f T).card = T.card + (offDiagonal f T).card := by
  have hinj : Set.InjOn (fun t : α => (t, t)) (↑T : Set α) :=
    fun _ _ _ _ hp => congrArg Prod.fst hp
  have hdiag : ((equalImagePairs f T).filter (fun p => p.1 = p.2)) =
      T.image (fun t => (t, t)) := by
    ext p
    rcases p with ⟨x, y⟩
    constructor
    · intro h
      have hxy := (Finset.mem_filter.mp h).2
      have hx := (Finset.mem_product.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1).1
      exact Finset.mem_image.mpr ⟨x, hx, Prod.ext rfl hxy⟩
    · rintro h
      obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h
      have h1 : a = x := congrArg Prod.fst hab
      have h2 : a = y := congrArg Prod.snd hab
      subst x
      subst y
      simp [equalImagePairs, ha]
  have h := Finset.filter_card_add_filter_neg_card_eq_card
    (s := equalImagePairs f T) (fun p : α × α => p.1 = p.2)
  rw [hdiag, Finset.card_image_of_injOn hinj] at h
  exact h.symm

theorem image_capacity {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α → β) (T : Finset α) (J : Finset β)
    (hJ : ∀ t ∈ T, f t ∈ J) :
    T.card ^ 2 ≤ J.card * (T.card + (offDiagonal f T).card) := by
  have ht : T.card = ∑ x ∈ J, (T.filter (fun t => f t = x)).card :=
    Finset.card_eq_sum_card_fiberwise (fun t ht => hJ t ht)
  have he := (equalImagePairs_card f T J hJ).symm.trans (diagonal_plus_offDiagonal f T)
  calc
    T.card ^ 2 = (∑ x ∈ J, (T.filter (fun t => f t = x)).card) ^ 2 := congrArg (· ^ 2) ht
    _ ≤ J.card * (∑ x ∈ J, (T.filter (fun t => f t = x)).card ^ 2) := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq J (fun _ => (1 : ℕ))
        (fun x => (T.filter (fun t => f t = x)).card)
    _ = J.card * (T.card + (offDiagonal f T).card) := by rw [he]

private def tripleEmbedding : ℤ × (ℤ × ℤ) ↪ Triple where
  toFun p := ⟨p.1, p.2.1, p.2.2⟩
  inj' := by
    intro p q h
    exact Prod.ext (congrArg Triple.l h)
      (Prod.ext (congrArg Triple.m h) (congrArg Triple.r h))

def blockTriples (L M R : Finset ℤ) : Finset Triple :=
  (L ×ˢ (M ×ˢ R)).map tripleEmbedding

theorem blockTriples_card (L M R : Finset ℤ) :
    (blockTriples L M R).card = L.card * M.card * R.card := by
  simp [blockTriples, Finset.card_product, Nat.mul_assoc]

theorem missing_slot_capacity {A L M R J : Finset ℤ}
    (hA : IsSidon (↑A : Set ℤ)) (hL : L ⊆ A) (hM : M ⊆ A) (hR : R ⊆ A)
    (hLM : ∀ l ∈ L, ∀ m ∈ M, l < m) (hMR : ∀ m ∈ M, ∀ r ∈ R, m < r)
    (hJ : ∀ t ∈ blockTriples L M R, reflect t ∈ J) :
    (L.card * M.card * R.card) ^ 2 ≤
      (J \ A).card *
        (L.card * M.card * R.card + (offDiagonal reflect (blockTriples L M R)).card) := by
  have hp : ∀ t ∈ blockTriples L M R, reflect t ∈ J \ A := by
    intro t ht
    obtain ⟨⟨l, m, r⟩, hm, ht'⟩ := Finset.mem_map.mp ht
    obtain ⟨hl, hmr⟩ := Finset.mem_product.mp hm
    obtain ⟨hm', hr⟩ := Finset.mem_product.mp hmr
    have hv : Valid (↑A : Set ℤ) t := by
      rw [← ht']
      exact ⟨hL hl, hM hm', hR hr, hLM l hl m hm', hMR m hm' r hr⟩
    exact Finset.mem_sdiff.mpr ⟨hJ t ht, reflection_forbidden hA hv⟩
  simpa only [blockTriples_card] using image_capacity reflect (blockTriples L M R) (J \ A) hp

#print axioms equalImagePairs_card
#print axioms diagonal_plus_offDiagonal
#print axioms image_capacity
#print axioms blockTriples_card
#print axioms missing_slot_capacity

end SidonEndpointReflection
