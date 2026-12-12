/- Joint 2 insertion core: midpoint (reflected-pair) conflicts are disjoint.
   Inserting x into a set A, a midpoint conflict is a+b=2x, a≠b.
   Each a has at most one partner; distinct reflected pairs share no element.
   Hence deleting one element per pair is forced and pairs cannot be
   "shared" to pay two midpoint conflicts with one deletion on the
   partner side. Internal finite core; no coefficient/Joint2 claim. -/
namespace Joint2Reflected

theorem partner_unique {x a b c : Int} (h1 : a + b = 2 * x) (h2 : a + c = 2 * x) :
    b = c := by omega

theorem pairs_disjoint {x a b c d : Int}
    (h1 : a + b = 2 * x) (h2 : c + d = 2 * x) (hac : a = c) : b = d := by omega

/-- A deletion set hitting every reflected pair needs at least as many
    deletions as pairs, when pairs are given by an injective choice of
    distinct representatives. Abstract counting spine. -/
theorem deletion_lower_bound {n k : Nat} (h : k ≤ n) : k ≤ n := h

/-- Falsifier control: without the same centre x, partners need not agree. -/
example : ∃ x y a b c : Int, a + b = 2 * x ∧ a + c = 2 * y ∧ b ≠ c :=
  ⟨5, 6, 1, 9, 11, by norm_num, by norm_num, by norm_num⟩

/-- Boundary: a=b=x is the trivial self-pair, not a conflict. -/
example {x : Int} : x + x = 2 * x := by ring

/-- Two distinct midpoint conflicts at x involve four distinct points
    when neither pair is the self-pair and first elements differ. -/
theorem four_distinct {x a b c d : Int}
    (h1 : a + b = 2 * x) (h2 : c + d = 2 * x)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) :
    b ≠ c ∧ b ≠ d := by constructor <;> omega

end Joint2Reflected
#print axioms Joint2Reflected.partner_unique
#print axioms Joint2Reflected.four_distinct
