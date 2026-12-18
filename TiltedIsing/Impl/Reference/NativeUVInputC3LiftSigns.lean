-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
import Mathlib.Tactic

/-! # Signed torus lifts for the Appendix C.3 UV band -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Each finite-band term has the same antiperiodic character, so a change
of lift acts on the C.3 band by the exact image sign. -/
theorem nativeUVC3SpatialBand_add_image (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ)
    (χ : Bool) (x : ℝ × ℝ) (a : ℤ × ℤ) :
    nativeUVC3SpatialBand L hL h M χ (x + referenceUV_imageDisplacement L a) =
      referenceDensityTorusImageSign a * nativeUVC3SpatialBand L hL h M χ x := by
  have hd : referenceUV_imageDisplacement L a = (L * (a.1 : ℝ), L * (a.2 : ℝ)) := rfl
  simp only [nativeUVC3SpatialBand, hd, referenceTorus_rawPhase_add_image L hL]
  rw [mul_left_comm (referenceDensityTorusImageSign a)]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_left_comm]

private theorem imageSign_sub (a b : ℤ × ℤ) :
    referenceDensityTorusImageSign (a-b) =
      referenceDensityTorusImageSign a * referenceDensityTorusImageSign b := by
  have hz (z : ℤ × ℤ) : referenceDensityTorusImageSign z = (-1 : ℂ)^(z.1+z.2) := by
    rw [neg_one_zpow_eq_ite, referenceDensityTorusImageSign]
  simp only [hz, Prod.fst_sub, Prod.snd_sub]
  rw [show a.1 - b.1 + (a.2 - b.2) = (a.1+a.2)-(b.1+b.2) by ring,
    zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), div_eq_mul_inv,
    neg_one_zpow_eq_ite (n := b.1+b.2)]
  split_ifs <;> simp

/-- A lift change multiplies the black row and white column by separate
image signs. Both signs are present before any BBF determinant is expanded. -/
theorem nativeUVC3OccurrenceCovariance_add_images {q : ℕ}
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) (χ χ' : Fin q → Bool)
    (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) (i j : Fin q) :
    nativeUVC3OccurrenceCovariance L hL h M χ χ'
      (fun k => x k + referenceUV_imageDisplacement L (a k))
      (fun k => y k + referenceUV_imageDisplacement L (b k)) i j =
      referenceDensityTorusImageSign (a i) *
        nativeUVC3OccurrenceCovariance L hL h M χ χ' x y i j *
        referenceDensityTorusImageSign (b j) := by
  simp only [nativeUVC3OccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · have hshift : (x i + referenceUV_imageDisplacement L (a i)) -
          (y j + referenceUV_imageDisplacement L (b j)) =
        (x i-y j) + referenceUV_imageDisplacement L (a i-b j) := by
      ext <;> simp only [referenceUV_imageDisplacement, Prod.fst_add, Prod.snd_add,
        Prod.fst_sub, Prod.snd_sub, Int.cast_sub] <;> ring
    rw [hshift, nativeUVC3SpatialBand_add_image, imageSign_sub]
    ring
  · simp

/-- Each signed BBF mark retains the product of the image signs of all
contracted endpoints. The residue and the explicit tree edges together
account for every endpoint exactly once. -/
theorem nativeUVC3MarkedDensity_add_images
    {V : Type*} [Fintype V] [LinearOrder V] {q d t : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+t)) (e : Fin t → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) (hL : 0 < L) (h : ℤ) (M : ℕ) (χ χ' : Fin q → Bool)
    (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) :
    let C := nativeUVC3OccurrenceCovariance L hL h M χ χ' x y
    let D := nativeUVC3OccurrenceCovariance L hL h M χ χ'
      (fun k => x k + referenceUV_imageDisplacement L (a k))
      (fun k => y k + referenceUV_imageDisplacement L (b k))
    referenceUV_markedDensity A id id e D u S H =
      ((∏ i, referenceDensityTorusImageSign (a i)) * ∏ j, referenceDensityTorusImageSign (b j)) *
        referenceUV_markedDensity A id id e C u S H := by
  intro C D
  let F := (∏ i, referenceDensityTorusImageSign (a i)) * ∏ j, referenceDensityTorusImageSign (b j)
  let K := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  have hcontract :
      contractionCovarianceProduct D H *
        (∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex D s H).det) =
      F * (contractionCovarianceProduct C H *
        ∫ s in K, (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det) := by
    simp only [← MeasureTheory.integral_const_mul]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro s _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex
      C D _ _ (nativeUVC3OccurrenceCovariance_add_images L hL h M χ χ' x y a b) s
  change referenceUV_markedDensity A id id e D u S H =
    F * referenceUV_markedDensity A id id e C u S H
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), hcontract]
  ring

end TiltedIsing.Impl.Reference
