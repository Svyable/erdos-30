/-
Erdős #44: full coefficient for a prescribed two-mark prefix.
A free restricted variant, not the open general conjecture or a novelty claim.
FC source: FormalConjectures/ErdosProblems/44.lean, blob
0d70210e1d78b782b33a4c64514f148e9981e89f.
https://www.erdosproblems.com/44
Pyramid: Bose–Chowla proof in SingerCore.lean (merged #18).
Bridge: use the affine line through 1 and g^d, not a fixed line through
a primitive element. Clone only the proof mechanism; certify the new line.
For 0<d<p, g^d cannot lie in the prime subfield; comparing coefficients
gives Sidon uniqueness. The logarithms contain 0 and d exactly.
Remove unwanted initial marks; the interval length is p²+O(1), not 2p².
-/
import Erdos44EmptyStart
import Mathlib.Tactic
import Mathlib.Data.Nat.Prime.Infinite

open Filter

namespace Erdos44.AnchoredPair

/-- The anchored Bose–Chowla ruler, with any fixed gap smaller than p. -/
theorem anchored_ruler {p d a : ℕ} (hp : p.Prime) (hd : 0 < d)
    (hdp : d < p) (ha : 0 < a) :
    ∃ C : Finset ℕ, C ⊆ Finset.Icc 1 (p^2+a) ∧ C.card = p ∧
      IsSidon (C : Set ℕ) ∧ a ∈ C ∧ a+d ∈ C := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp2 : 2 ≤ p := hp.two_le
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := (GaloisField p 2)ˣ)
  have horder : orderOf g = p^2-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units,
      GaloisField.card p 2 (by norm_num)]
  have hpp : 2*p ≤ p^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right p hp2
  have hmpos : 0 < p^2-1 := by omega
  have hdm : d < p^2-1 := by omega
  let β : GaloisField p 2 := (↑(g^d) : GaloisField p 2)-1
  have hβ_not_mem : β ∉ Set.range (algebraMap (ZMod p) (GaloisField p 2)) := by
    rintro ⟨c,hc⟩
    have he : algebraMap (ZMod p) (GaloisField p 2) (c+1) =
        (↑(g^d) : GaloisField p 2) := by
      rw [map_add,map_one,hc]
      dsimp [β]
      ring
    have hc0 : c+1 ≠ 0 := by
      intro hz
      rw [hz,map_zero] at he
      exact Units.ne_zero (g^d) he.symm
    have hpow : (↑(g^d) : GaloisField p 2)^(p-1) = 1 := by
      rw [← he, ← map_pow, ZMod.pow_card_sub_one_eq_one hc0, map_one]
    have hu : (g^d)^(p-1) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,Units.val_one]
      exact hpow
    rw [← pow_mul] at hu
    have hv := orderOf_dvd_of_pow_eq_one hu
    rw [horder] at hv
    have hpos : 0 < d*(p-1) := Nat.mul_pos hd (by omega)
    have hlt : d*(p-1) < p*(p-1) :=
      Nat.mul_lt_mul_of_pos_right hdp (by omega)
    have hle : p*(p-1) ≤ p^2-1 := by
      rw [Nat.mul_sub_left_distrib, pow_two, mul_one]
      omega
    exact (not_lt_of_ge (Nat.le_of_dvd hpos hv)) (lt_of_lt_of_le hlt hle)
  have hβ0 : β ≠ 0 := by
    intro hz
    exact hβ_not_mem ⟨0,by simp [hz]⟩
  have key : ∀ x y : ZMod p,
      algebraMap (ZMod p) (GaloisField p 2) x * β =
        algebraMap (ZMod p) (GaloisField p 2) y → x=0 ∧ y=0 := by
    intro x y hxy
    by_cases hx : x=0
    · subst hx
      simp only [map_zero,zero_mul] at hxy
      exact ⟨rfl, FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p 2)
        (by simpa using hxy.symm)⟩
    · exfalso
      apply hβ_not_mem
      refine ⟨y/x,?_⟩
      rw [map_div₀,div_eq_iff (by
        exact fun h => hx ((FaithfulSMul.algebraMap_injective (ZMod p)
          (GaloisField p 2)) (by simpa using h))),mul_comm]
      exact hxy.symm
  let line : ZMod p → GaloisField p 2 := fun x =>
    1+β*algebraMap (ZMod p) (GaloisField p 2) x
  have hline0 : ∀ x, line x ≠ 0 := by
    intro x hz
    have he : algebraMap (ZMod p) (GaloisField p 2) x * β =
        algebraMap (ZMod p) (GaloisField p 2) (-1) := by
      rw [map_neg,map_one]
      dsimp [line] at hz
      linear_combination hz
    have hh := (key _ _ he).2
    exact (neg_ne_zero.mpr one_ne_zero) hh
  have hline_inj : Function.Injective line := by
    intro x y he
    dsimp [line] at he
    have he' := add_left_cancel he
    exact FaithfulSMul.algebraMap_injective (ZMod p) (GaloisField p 2)
      (mul_left_cancel₀ hβ0 he')
  have hex : ∀ x : ZMod p, ∃ k : ℕ, g^k = Units.mk0 (line x) (hline0 x) := by
    intro x
    exact (Submonoid.mem_powers_iff _ _).mp
      (mem_powers_iff_mem_zpowers.mpr (hg _))
  choose k hk using hex
  let φ : ZMod p → ℕ := fun x => k x % (p^2-1)
  have hφ_lt : ∀ x, φ x < p^2-1 := fun x => Nat.mod_lt _ hmpos
  have hφ_unit : ∀ x, g^(φ x) = Units.mk0 (line x) (hline0 x) := by
    intro x
    have he : g^(φ x) = g^(k x) := by
      dsimp [φ]
      rw [← horder]
      exact pow_mod_orderOf g (k x)
    exact he.trans (hk x)
  have hφ_pow : ∀ x, (↑g : GaloisField p 2)^(φ x) = line x := by
    intro x
    have h := congrArg (fun u : (GaloisField p 2)ˣ => (u : GaloisField p 2)) (hφ_unit x)
    simpa [Units.val_pow_eq_pow_val] using h
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply hline_inj
    rw [← hφ_pow x, ← hφ_pow y,hxy]
  have hφ_zero : φ 0 = 0 := by
    have hu : g^(φ 0) = g^0 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,hφ_pow]
      simp [line]
    have he := (isOfFinOrder_of_finite g).pow_inj_mod.mp hu
    rw [horder, Nat.mod_eq_of_lt (hφ_lt 0), Nat.zero_mod] at he
    exact he
  have hφ_one : φ 1 = d := by
    have hu : g^(φ 1) = g^d := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val,hφ_pow]
      simp only [line,map_one,mul_one,β] <;> ring
    have he := (isOfFinOrder_of_finite g).pow_inj_mod.mp hu
    rw [horder, Nat.mod_eq_of_lt (hφ_lt 1), Nat.mod_eq_of_lt hdm] at he
    exact he
  let C := Finset.univ.image (fun x : ZMod p => a+φ x)
  have hCmem : ∀ n, n ∈ C ↔ ∃ x : ZMod p, a+φ x=n := by
    intro n
    simp [C]
  refine ⟨C,?_,?_,?_,?_,?_⟩
  · intro n hn
    obtain ⟨x,rfl⟩ := (hCmem n).mp hn
    exact Finset.mem_Icc.mpr ⟨by omega,by have := hφ_lt x; omega⟩
  · dsimp [C]
    rw [Finset.card_image_of_injOn
      (fun x _ y _ hxy => hφ_inj (by omega : φ x=φ y)),
      Finset.card_univ,ZMod.card p]
  · intro i hi j hj u hu v hv he
    obtain ⟨x,rfl⟩ := (hCmem i).mp hi
    obtain ⟨y,rfl⟩ := (hCmem j).mp hj
    obtain ⟨z,rfl⟩ := (hCmem u).mp hu
    obtain ⟨w,rfl⟩ := (hCmem v).mp hv
    have hexp : φ x+φ z=φ y+φ w := by omega
    have hmul : line x*line z=line y*line w := by
      rw [← hφ_pow x,← hφ_pow z,← hφ_pow y,← hφ_pow w,
        ← pow_add,← pow_add,hexp]
    have hfac : β*(algebraMap (ZMod p) (GaloisField p 2) (x*z-y*w)*β -
        algebraMap (ZMod p) (GaloisField p 2) (y+w-(x+z)))=0 := by
      dsimp [line] at hmul
      push_cast
      linear_combination hmul
    have hcoeff := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hβ0)
    obtain ⟨hp',hs'⟩ := key _ _ hcoeff
    have hprod : x*z=y*w := sub_eq_zero.mp hp'
    have hsum : x+z=y+w := (sub_eq_zero.mp hs').symm
    have hfactor : (x-y)*(x-w)=0 := by
      linear_combination x*hsum-hprod
    rcases mul_eq_zero.mp hfactor with hxy | hxw
    · left
      have h1 := sub_eq_zero.mp hxy
      subst y
      have h2 : z=w := add_left_cancel hsum
      subst w
      exact ⟨rfl,rfl⟩
    · right
      have h1 := sub_eq_zero.mp hxw
      subst w
      have h2 : z=y := by
        rw [add_comm y x] at hsum
        exact add_left_cancel hsum
      subst y
      exact ⟨rfl,rfl⟩
  · exact (hCmem a).mpr ⟨0,by rw [hφ_zero,add_zero]⟩
  · exact (hCmem (a+d)).mpr ⟨1,by rw [hφ_one]⟩

/-- Keep the two anchors, discard all other marks at most N.
At most N marks are discarded, independent of p. -/
theorem pair_extension_finite {a b N p : ℕ}
    (ha : 0 < a) (hab : a < b) (hb : b ≤ N) (hp : p.Prime) (hpN : N < p) :
    ∃ T ⊆ Finset.Icc (N+1) (p^2+a),
      IsSidon (↑(({a,b} : Finset ℕ) ∪ T) : Set ℕ) ∧
      p ≤ (({a,b} : Finset ℕ) ∪ T).card+N := by
  obtain ⟨C,hC,hcard,hs,hca,hcb⟩ := anchored_ruler hp
    (show 0 < b-a by omega) (show b-a < p by omega) ha
  have hcb' : b ∈ C := by
    rwa [show a+(b-a)=b by omega] at hcb
  let T := C.filter (fun x => N < x)
  have hT : T ⊆ C := Finset.filter_subset _ _
  have hA : ({a,b} : Finset ℕ) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hU : ({a,b} : Finset ℕ) ∪ T ⊆ C := Finset.union_subset hA hT
  have hcover : C ⊆ T ∪ Finset.Icc 1 N := by
    intro x hx
    by_cases hxN : N < x
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx,hxN⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp (hC hx)).1,by omega⟩))
  have hsize := (Finset.card_le_card hcover).trans
    (Finset.card_union_le (s := T) (t := Finset.Icc 1 N))
  have htcard : T.card ≤ (({a,b} : Finset ℕ) ∪ T).card :=
    Finset.card_le_card (by intro x hx; exact Finset.mem_union.mpr (Or.inr hx))
  refine ⟨T,?_,Set.IsSidon.subset hs (Finset.coe_subset.mpr hU),?_⟩
  · intro x hx
    have hh := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨by omega,(Finset.mem_Icc.mp (hC hh.1)).2⟩
  · rw [hcard] at hsize
    have hI : (Finset.Icc 1 N).card = N := by simp
    rw [hI] at hsize
    omega

/-- Full asymptotic coefficient for every two-mark prefix, with exactly
the original extension cutoff and no factor-of-two separation loss. -/
theorem pair_extension (a b N : ℕ)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ N) (ε : ℝ) (hε : 0 < ε) :
    ∃ᵉ (M > N) (T ⊆ Finset.Icc (N+1) M),
      IsSidon (↑(({a,b} : Finset ℕ) ∪ T) : Set ℕ) ∧
      (1-ε)*Real.sqrt M ≤ (({a,b} : Finset ℕ) ∪ T).card := by
  obtain ⟨k,hk⟩ := exists_nat_gt (((N : ℝ)+a+1)/ε)
  obtain ⟨p,hpge,hp⟩ := Nat.exists_infinite_primes (max (N+1) k)
  have hpN : N < p := by omega
  have hpk : k ≤ p := by omega
  have hpr : (k : ℝ) ≤ p := by exact_mod_cast hpk
  have hεp : (N : ℝ)+a+1 < ε*p := by
    have hh := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hk hpr)
    linarith
  obtain ⟨T,hT,hs,hsize⟩ := pair_extension_finite ha hab hb hp hpN
  have hp2 : 2 ≤ p := hp.two_le
  have hpSq : p ≤ p^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left p (by omega)
  have hM : N < p^2+a := by omega
  have hsqrt : Real.sqrt ((p^2+a : ℕ) : ℝ) ≤ (p : ℝ)+a := by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · push_cast
      have hap : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      have hpp : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
      nlinarith [mul_nonneg (show 0 ≤ (a : ℝ) by positivity)
        (show 0 ≤ (p : ℝ) by positivity),
        mul_nonneg (show 0 ≤ (a : ℝ) by positivity) (show 0 ≤ (a : ℝ)-1 by linarith)]
  have hsizeR : (p : ℝ) ≤ ((({a,b} : Finset ℕ) ∪ T).card : ℝ)+N := by
    exact_mod_cast hsize
  refine ⟨p^2+a,hM,T,hT,hs,?_⟩
  by_cases h : ε ≤ 1
  · have hmul := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 1-ε by linarith)
    have hnon : 0 ≤ ε*(a : ℝ) := by positivity
    linarith
  · have hmul : (1-ε)*Real.sqrt ((p^2+a : ℕ) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)
    exact hmul.trans (by positivity)

/-- Boundary and perturbation: the gap must be positive for distinct anchors. -/
theorem pair_example : ∃ C : Finset ℕ, C ⊆ Finset.Icc 1 26 ∧
    C.card=5 ∧ IsSidon (C : Set ℕ) ∧ 1 ∈ C ∧ 4 ∈ C :=
  anchored_ruler (by decide : Nat.Prime 5) (by decide : 0<3)
    (by decide : 3<5) (by decide : 0<1)

end Erdos44.AnchoredPair

#print axioms Erdos44.AnchoredPair.anchored_ruler
#print axioms Erdos44.AnchoredPair.pair_extension_finite
#print axioms Erdos44.AnchoredPair.pair_extension
#print axioms Erdos44.AnchoredPair.pair_example
