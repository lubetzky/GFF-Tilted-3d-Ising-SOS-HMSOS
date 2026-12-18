-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedRoleProduct
public import TiltedIsing.Impl.RG.ReferencePlanarReferenceFamily
import Mathlib.Tactic

/-! # Chiral factors for bare selections

Every original black occurrence contributes either a contracted-row factor or
an external-field factor. The identity is valid even for zero multipliers.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Classical

/-- Split the product over original black slots into contracted black rows and
retained black fields for an actual bare selection. -/
theorem referencePlanar_bareSelection_chiral_factors {r q f : ℕ}
    (χ : Fin q → Bool) (t : {t // t ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (c : Bool → ℂ) :
    (∏ z : ReferenceUVBareSlot r q,
      if ((jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm z).2.val % 2 = 0
      then c (referenceUV_bareChirality χ ((jetKernelOneStepInputEnum
        (referenceUV_bareDegree r q)).symm z)) else 1) =
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) *
      ∏ i, if (referenceUV_bareRetainedWord χ t i).2
        then c (referenceUV_bareRetainedWord χ t i).1 else 1 := by
  let role := referenceUV_bareRole t.val
  have hs := (Finset.mem_filter.mp t.property).2
  let e := firstTreeBalancedRoleEnum role hs.1
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let a : ReferenceUVBareSlot r q → ℂ := fun z =>
    if (slot z).2.val % 2 = 0 then c (referenceUV_bareChirality χ (slot z)) else 1
  have hw : ∀ i, a (firstTreeRoleWhiteSlot role hs.1 i) = 1 := by
    intro i
    have hr := firstTreeRoleWhiteSlot_role role hs.1 i
    dsimp [role, referenceUV_bareRole] at hr
    split_ifs at hr with hmem heven <;> simp_all [a, slot, role]
  have hb : ∀ i, a (firstTreeRoleBlackSlot role hs.1 i) =
      c ((referencePlanar_bareSelection χ t j).blackChirality i) := by
    intro i
    have hr := firstTreeRoleBlackSlot_role role hs.1 i
    dsimp [role, referenceUV_bareRole] at hr
    split_ifs at hr with hmem heven <;>
      simp_all [a, slot, referencePlanar_bareSelection, referenceUV_bareSelectedCoefficient,
        firstTreeRoleBlackSlot, role]
  have he : (∏ i, a (firstTreeRoleExternalSlot role hs.1 i)) =
      ∏ i, if (referenceUV_bareRetainedWord χ t i).2
        then c (referenceUV_bareRetainedWord χ t i).1 else 1 := by
    rw [← Fintype.prod_equiv (finCongr hs.2.symm)]
    intro i
    let z := referenceUV_bareRetainedSlot t i
    change (if decide (z.2.val % 2 = 0) then c (referenceUV_bareChirality χ z) else 1) =
      (if z.2.val % 2 = 0 then c (referenceUV_bareChirality χ z) else 1)
    by_cases hz : z.2.val % 2 = 0 <;> simp [hz]
  have H := referencePlanar_roleProduct_black_external role hs.1 a hw
  rw [he] at H
  simp_rw [hb] at H
  exact H

/-- The contracted-row factor times the retained-field factor is independent
of the selection, including when a multiplier vanishes. -/
theorem referencePlanar_bareSelection_chiral_factors_eq {r q f : ℕ}
    (χ : Fin q → Bool) (t u : {t // t ∈ referenceUV_bareSelections r q f})
    (j k : Fin f ⊕ Fin q) (c : Bool → ℂ) :
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) *
      (∏ i, if (referenceUV_bareRetainedWord χ t i).2
        then c (referenceUV_bareRetainedWord χ t i).1 else 1) =
    (∏ i, c ((referencePlanar_bareSelection χ u k).blackChirality i)) *
      (∏ i, if (referenceUV_bareRetainedWord χ u i).2
        then c (referenceUV_bareRetainedWord χ u i).1 else 1) := by
  rw [← referencePlanar_bareSelection_chiral_factors χ t j c,
    ← referencePlanar_bareSelection_chiral_factors χ u k c]

/-- For nonzero chiral factors, selections with the same retained word have
the same contracted-row product. -/
theorem referencePlanar_bareSelection_chiral_product_eq_of_word {r q f : ℕ}
    (χ : Fin q → Bool) (t u : {t // t ∈ referenceUV_bareSelections r q f})
    (j k : Fin f ⊕ Fin q) (c : Bool → ℂ) (hc : ∀ ω, c ω ≠ 0)
    (hword : referenceUV_bareRetainedWord χ t = referenceUV_bareRetainedWord χ u) :
    (∏ i, c ((referencePlanar_bareSelection χ t j).blackChirality i)) =
      ∏ i, c ((referencePlanar_bareSelection χ u k).blackChirality i) := by
  have h := referencePlanar_bareSelection_chiral_factors_eq χ t u j k c
  rw [hword] at h
  apply mul_right_cancel₀ ?_ h
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  split_ifs
  · exact hc _
  · exact one_ne_zero

end TiltedIsing.Impl.RG
