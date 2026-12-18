-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPositionWords
public import TiltedIsing.Impl.RG.ReferenceDensityScalarCumulantComparison
import Mathlib.Tactic

/-! # The signed scalar position cumulant on the physical cutoff carrier -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The complete scalar cumulant is evaluated on the same finite
density words. The covariance sign contributes one minus sign for
each source and two for each interaction. -/
theorem referenceDensityPositionCumulant_eq_signedReadout
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (n : ℕ)
    (χ : Fin m → Bool) (x : ReferenceUVBarePositions r m) :
    let C := referenceUV_bandCovariance L hL h (h+(n : ℤ)) N
    let X := referenceDensitySpatialBareWord L hL N χ x
    firstSourceCumulantMultilinear (gaussianCovarianceFunctional C) X =
      (-1 : ℂ)^m * referenceUV_bareFourierCumulantCoord L hL χ N h n
        (∅ : Finset (Fin (2*0))) (fun _ _ => 0) x := by
  intro C X
  have hraw : referenceUV_bareFourierCumulantCoord L hL χ N h n
      (∅ : Finset (Fin (2*0))) (fun _ _ => 0) x =
      firstSourceCumulantMultilinear (gaussianCovarianceFunctional (-C)) X := by
    unfold referenceUV_bareFourierCumulantCoord
    dsimp only
    let F := firstTreeOriginalFastVectors (d := 0) (referenceUV_bareSlotBlack r m) id id
    let Z := fun _ : ReferenceUVBareSlot r m =>
      ((0 : GeneratorSpace (Fintype.card (JetKernelOneStepInputSlots
        (referenceUV_bareDegree r m)))), (0 : GeneratorSpace 0))
    have hF : F + Z = F := add_zero F
    change (monomialBasis 0).coord ∅ (gaussianCovarianceJointCumulant (-C) _) = _
    rw [hF]
    rw [← referenceDensityCumulant_coord_empty_eq_scalar (d := 0) (-C) X]
    apply congrArg ((monomialBasis 0).coord ∅)
    apply congrArg (gaussianCovarianceJointCumulant (-C))
    funext i
    exact referenceDensitySpatialBareWord_eq_insertion L hL N χ x i
  let a : Fin (r+m) → ℂ := fun i => if i.val < r then 1 else -1
  have hsign : (∏ i, a i) = (-1 : ℂ)^m := by
    rw [Fin.prod_univ_add]
    have hr (i : Fin r) : a (i.castAdd m) = 1 := by simp [a, i.isLt]
    have hm (i : Fin m) : a (i.natAdd r) = -1 := by
      have hi : ¬ r + i.val < r := by omega
      simp [a, hi]
    simp_rw [hr, hm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  have hX (i : Fin (r+m)) :
      ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I id id) (X i) = a i • X i := by
    dsimp only [X, a]
    unfold referenceDensitySpatialBareWord
    by_cases hi : i.val < r
    · simp only [dite_eq_left hi, ite_eq_left hi, map_mul,
        referenceDensityTorusDensity_map_imaginaryUnit, neg_mul_neg, one_smul]
    · simp only [dite_eq_right hi, ite_eq_right hi,
        referenceDensityTorusDensity_map_imaginaryUnit, neg_one_smul]
  rw [hraw, ← hsign]
  exact (referenceDensityCumulant_neg_covariance_of_vertexSigns C X a hX).symm

end TiltedIsing.Impl.RG
