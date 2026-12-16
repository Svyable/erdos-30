#!/usr/bin/env python3
"""Add exact deficit accounting to a pinned Apache-2.0 donor checkout.

This script deliberately leaves all original theorems and copyright
notices intact. It derives new proof bodies from exact pinned anchors
in SidonL2.lean; the generated file is built in the donor checkout only.
No foreign theorem is treated as certified merely because it exists.
"""
from pathlib import Path
import subprocess
import sys

SHA = "d0fed5eb17a0426516170aabfd993b93ab1614cd"
root = Path(sys.argv[1]).resolve()
actual = subprocess.check_output(["git","-C",str(root),"rev-parse","HEAD"],text=True).strip()
if actual != SHA:
    raise SystemExit(f"wrong donor head {actual}")
p = root / "SidonUpperBound/SidonL2.lean"
original = subprocess.check_output(["git","-C",str(root),"show",SHA+":SidonUpperBound/SidonL2.lean"],text=True)

def replace_once(s,old,new):
    if s.count(old)!=1:
        raise ValueError("nonunique anchor: "+old[:180])
    return s.replace(old,new,1)

definitions = r"""
/-! ## Svyable exact deficit adapter (2026-12-13)
Adapted from the preceding Apache-2.0 SidonUpperBound declarations.
Original authors and license above. The original proof is unchanged.
-/

def realizedShort (A : Finset ℕ) (M : ℕ) : Finset ℕ :=
  ((((A ×ˢ A).filter fun p : ℕ × ℕ => p.1 < p.2).filter
    fun p : ℕ × ℕ => p.2-p.1 ≤ M).image fun p : ℕ × ℕ => p.2-p.1)

def missingShort (A : Finset ℕ) (M : ℕ) : Finset ℕ :=
  Finset.Icc 1 M \ realizedShort A M

noncomputable def missingWeight (A : Finset ℕ) (M : ℕ) : ℝ :=
  ∑ d ∈ missingShort A M, kernelG ((d : ℝ) / (M : ℝ))

"""
start = original.index("theorem innerNu_S_S_le ")
end = original.index("/-! ### Step 3",start)
proof = original[start:end].strip()
proof = replace_once(proof, "theorem innerNu_S_S_le ", "theorem innerNu_S_S_exact ")
proof = replace_once(proof,
    "innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) ≤\n      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 := by",
    "innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) =\n      (M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3 -\n        2 * (M : ℝ) * missingWeight A M := by")
proof = replace_once(proof, "have hP1_le : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) ≤\n      ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) := by",
    "have hP1_eq : ∑ p ∈ P1, kernelG (((p.2 : ℝ) - (p.1 : ℝ)) / (M : ℝ)) =\n      (∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ))) - missingWeight A M := by")
end_anchor = "    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ ↦ kernelG_nonneg _"
i=proof.index(end_anchor)
proof=proof[:i]+"""    have hpart := Finset.sum_sdiff himg
      (f := fun d : ℕ => kernelG ((d : ℝ) / (M : ℝ)))
    change (∑ d ∈ missingShort A M, kernelG ((d : ℝ) / (M : ℝ))) +
      (∑ d ∈ P1_le.image (fun p : ℕ × ℕ => p.2-p.1),
        kernelG ((d : ℝ) / (M : ℝ))) =
      ∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ)) at hpart
    unfold missingWeight
    linarith only [hpart]
  rw [hsum_split, hP1_eq]
  have hGsum := two_mul_sum_kernelG_Icc hM
  have hrew : 2 * (∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ))) =
      (M : ℝ) - 4 / 3 + 1 / (3 * (M : ℝ)) := hGsum
  have hh : (M : ℝ) * (4 / 3 * (A.card : ℝ) +
      2 * ((∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ))) -
        missingWeight A M)) =
      (M : ℝ)^2 + 4/3*((A.card : ℝ)-1)*(M : ℝ) + 1/3 -
        2*(M : ℝ)*missingWeight A M := by
    rw [show (4 / 3 : ℝ) * (A.card : ℝ) +
        2 * ((∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ) / (M : ℝ))) -
          missingWeight A M) =
        4/3*(A.card : ℝ) +
          2*(∑ d ∈ Finset.Icc 1 M, kernelG ((d : ℝ)/(M : ℝ))) -
            2*missingWeight A M by ring, hrew]
    field_simp [ne_of_gt hM_pos]
    ring
  exact hh
"""
# Retain the original integrability argument, but expose its actual Gram
# determinant before either of the two upper estimates is used.
s = original.index("theorem sidon_L2_inequality ")
e = original.index("\nend SidonUpperBound",s)
gram = original[s:e].strip()
gram = replace_once(gram,"theorem sidon_L2_inequality ","theorem sidon_Gram ")
# hR and hS aren't necessary for the exact Gram inequality.
gram = replace_once(gram,
    "    (hR : 4 ≤ ((N : ℝ) - 1 + (M : ℝ)) / (M : ℝ))\n    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) (hS : IsSidon (A : Set ℕ)) :",
    "    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N) :")
gram = replace_once(gram,
    "    ((A.card : ℝ) * (M : ℝ)) ^ 2 ≤\n      ((N : ℝ) - 1 + (2 / 3 : ℝ) * (M : ℝ) + 205 * T * (2 : ℝ) ^ (-R)) *\n      ((M : ℝ) ^ 2 + (4 / 3 : ℝ) * ((A.card : ℝ) - 1) * (M : ℝ) + 1 / 3) := by",
    "    ((A.card : ℝ) * (M : ℝ)) ^ 2 ≤\n      innerNu T (sidonW (M : ℝ) T) (sidonW (M : ℝ) T) *\n      innerNu T (sidonS A (M : ℝ)) (sidonS A (M : ℝ)) := by")
gram = gram.replace("    let R : ℝ := T / (M : ℝ)","    let _R : ℝ := T / (M : ℝ)",1)
gram = gram[:gram.index("  have h2 := innerNu_S_S_le")] + "  rw [h1] at hCS\n  exact hCS\n"
extra = definitions + "\n" + proof + "\n\n" + gram + """
#print axioms SidonUpperBound.innerNu_S_S_exact
#print axioms SidonUpperBound.sidon_Gram

"""
p.write_text(replace_once(original,"\nend SidonUpperBound\n","\n"+extra+"\nend SidonUpperBound\n"))
print("Generated exact missing-weight and Gram adapter from",SHA)
