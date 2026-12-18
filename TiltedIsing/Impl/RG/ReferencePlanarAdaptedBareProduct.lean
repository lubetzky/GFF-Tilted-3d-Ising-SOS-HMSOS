-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedOrderedFactor
import Mathlib.Tactic

/-! # Bare chiral product

Each coupling insertion contributes one black occurrence of each chirality;
each source contributes one black occurrence of its assigned chirality.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- Evaluate the original black-slot product before selecting retained fields. -/
theorem referencePlanar_bare_chiral_product {r q : ℕ}
    (χ : Fin q → Bool) (c : Bool → ℂ) :
    (∏ z : ReferenceUVBareSlot r q,
      if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm z).2.val % 2 = 0
      then c (referenceUV_bareChirality χ ((jetKernelOneStepInputEnum
        (referenceUV_bareDegree r q)).symm z)) else 1) =
      (c false * c true)^r * ∏ i, c (χ i) := by
  have he : (∏ z : ReferenceUVBareSlot r q,
      if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm z).2.val % 2 = 0
      then c (referenceUV_bareChirality χ ((jetKernelOneStepInputEnum
        (referenceUV_bareDegree r q)).symm z)) else 1) =
      ∏ z : JetKernelOneStepInputSlots (referenceUV_bareDegree r q),
        if z.2.val % 2 = 0 then c (referenceUV_bareChirality χ z) else 1 := by
    apply (Fintype.prod_equiv (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)) _ _ ?_).symm
    intro z
    rw [(jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm_apply_apply z]
  rw [he, Fintype.prod_sigma]
  rw [Fin.prod_univ_add]
  have hleft (i : Fin r) :
      (∏ j : Fin (referenceUV_bareDegree r q (Fin.castAdd q i)),
        if j.val % 2 = 0 then c (referenceUV_bareChirality χ ⟨Fin.castAdd q i, j⟩)
        else 1) = c false * c true := by
    have hi : (Fin.castAdd q i).val < r := i.isLt
    simp only [referenceUV_bareChirality, dif_pos hi]
    change (∏ j : Fin (referenceUV_bareDegree r q (Fin.castAdd q i)),
      if j.val % 2 = 0 then c (decide (2 ≤ j.val)) else 1) = _
    have aux (n : ℕ) (hn : n = 4) :
        (∏ j : Fin n, if j.val % 2 = 0 then c (decide (2 ≤ j.val)) else 1) =
          c false * c true := by
      subst n
      norm_num [Fin.prod_univ_succ]
    apply aux
    simp [referenceUV_bareDegree]
  have hright (i : Fin q) :
      (∏ j : Fin (referenceUV_bareDegree r q (Fin.natAdd r i)),
        if j.val % 2 = 0 then c (referenceUV_bareChirality χ ⟨Fin.natAdd r i, j⟩)
        else 1) = c (χ i) := by
    have hi : ¬ (Fin.natAdd r i).val < r := by simp
    simp only [referenceUV_bareChirality, dif_neg hi]
    simp only [Fin.val_natAdd, Nat.add_sub_cancel_left]
    change (∏ j : Fin (referenceUV_bareDegree r q (Fin.natAdd r i)),
      if j.val % 2 = 0 then c (χ i) else 1) = _
    have aux (n : ℕ) (hn : n = 2) :
        (∏ j : Fin n, if j.val % 2 = 0 then c (χ i) else 1) = c (χ i) := by
      subst n
      norm_num [Fin.prod_univ_succ]
    apply aux
    simp [referenceUV_bareDegree]
  simp_rw [hleft, hright]
  simp

/-- The contracted chiral factor at any retained word, expressed through
the coupling order and source chiralities. -/
theorem referencePlanar_bareSelection_chiral_product_by_order {r q f : ℕ}
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0) :
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) =
      ((c false * c true)^r * ∏ i, c (χ i)) /
        (∏ i, if (referenceUV_bareRetainedWord χ t i).2
          then c (referenceUV_bareRetainedWord χ t i).1 else 1) := by
  rw [referencePlanar_bareSelection_chiral_product_explicit χ t j c hc,
    referencePlanar_bare_chiral_product]

end TiltedIsing.Impl.RG
