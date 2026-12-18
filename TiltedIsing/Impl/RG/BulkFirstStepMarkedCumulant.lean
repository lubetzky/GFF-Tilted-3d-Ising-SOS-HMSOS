-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepMarkedExternal
public import TiltedIsing.Impl.RG.FirstTreesMarkedSpatial
import Mathlib.Tactic

/-! # Source-marked spatial bound before endpoint relaxation

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The same actual Gaussian cumulant is estimated with
source endpoints retained in its spatial weight. The root may be an
input source, so no external-field factor is required to be present.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

/-- General positive-weight version of the actual cumulant/history
comparison. The history-dependent geometric estimate is charged before
the endpoint relaxation, so the weighted covariance need not be Gram. -/
theorem firstBulkCumulant_weighted_history_bound {r m q d t : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (u v : Fin q → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (black white : Fin q → FieldOccurrence) (a : ℝ)
    (weight : Finset (Fin (2*d)) → ℝ) (hweight : ∀ U, 0 ≤ weight U)
    (budget : ℝ) (hbudget : 0 ≤ budget)
    (hword : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
      (∑ U, ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖*weight U) ≤
        Real.exp (2*a*firstTreeHistoryCost black white h)*budget) :
    (∑ U, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (family.insertion (gaussianPhysicalSourceVectors b w e)))‖*weight U) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a)) *
        (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖))*budget) := by
  let E := ∑ U : Finset (Fin (2*d)),
    ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖*weight U
  let G := (∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)
  have hE : 0 ≤ E := Finset.sum_nonneg (fun U _ => mul_nonneg (norm_nonneg _) (hweight U))
  have hG : 0 ≤ G := by dsimp [G]; positivity
  calc
    _ ≤ firstTreeMarkedMajorant family.blackVertex family.whiteVertex
        (C.submatrix b w) u v * E := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U hU
      exact mul_le_mul_of_nonneg_right
        (firstTreeExternalCoefficient_norm_le C family b w e heven u v hgram U) (hweight U)
          |>.trans_eq (mul_assoc _ _ _)
    _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
          (‖contractionCovarianceProduct (C.submatrix b w) h‖ *
            Real.exp (2*a*firstTreeHistoryCost black white h))*(G*budget) := by
      unfold firstTreeMarkedMajorant
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h hh
      have hg := firstTreeResidualGramWeight_le_completed u v h
      have hmul := mul_le_mul hg (hword S hS h hh) hE hG
      have hh' := mul_le_mul_of_nonneg_left hmul
        (norm_nonneg (contractionCovarianceProduct (C.submatrix b w) h))
      convert hh' using 1 <;> dsimp only [E,G] <;> ring
    _ ≤ firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a))*(G*budget) := by
      rw [firstTreeEndpointSum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (firstTreeHistory_weighted_endpoint_bound S.toList family.blackVertex family.whiteVertex
          (C.submatrix b w) black white (2*a)) (mul_nonneg hG hbudget)

/-- Source-input rooting of an actual even-word Gaussian cumulant.
Every marked source endpoint is covered before the external legs are
summed. This includes the scalar coefficient when the external word is
empty, unlike a bound rooted only at a remaining fermion field. -/
theorem firstBulkCumulant_source_input_spatial_bound {r m q d t : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (u v : Fin q → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (black white : Fin q → FieldOccurrence) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (internal a : ℝ) (ha : 0 ≤ a)
    (hcover : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
      ∃ p : FirstTreeTraversalPlan, marks ⊆ p.support ∧ (∀ i, centre i ∈ p.support) ∧
        p.cost ≤ internal+firstTreeHistoryCost black white h) :
    (∑ U, ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image output))) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a)) *
        (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) *
          (Real.exp (2*a*internal)*∏ i : Fin t, ∑ y, ‖e i y‖*
            Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)))) := by
  apply firstBulkCumulant_weighted_history_bound C family b w e u v heven hgram black white a
    (fun U => Real.exp (a*anchoredTreeLength (marks ∪ U.image output)))
    (fun _ => (Real.exp_pos _).le) _ (by positivity)
  intro S hS h hh
  obtain ⟨p,hm,hc,hp⟩ := hcover S hS h hh
  apply (firstBulkMarkedExternalWord_input_bound e p marks hm centre output hc a ha).trans
  have hle : Real.exp (2*a*p.cost) ≤
      Real.exp (2*a*firstTreeHistoryCost black white h)*Real.exp (2*a*internal) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle
    (show 0 ≤ ∏ i : Fin t, ∑ y, ‖e i y‖*
      Real.exp (2*a*occurrenceEdgeCost (centre i) (output y)) by positivity)

/-- Remaining-field rooting of the same actual source-marked cumulant.
The spatial support still includes every source endpoint, and the
external leg at the prescribed root is evaluated before summation. -/
theorem firstBulkCumulant_source_output_spatial_bound {r m q d t : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (u v : Fin q → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (black white : Fin q → FieldOccurrence) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (marks : Finset FieldOccurrence)
    (root : Fin (2*d)) (internal a : ℝ) (ha : 0 ≤ a)
    (hcover : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
      ∃ p : FirstTreeTraversalPlan, marks ⊆ p.support ∧ (∀ i, centre i ∈ p.support) ∧
        p.cost ≤ internal+firstTreeHistoryCost black white h) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
        Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a)) *
        (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) *
          (Real.exp (2*a*internal)*firstTreeMarkedSpatialLegs e centre output root (2*a))) := by
  have h := firstBulkCumulant_weighted_history_bound C family b w e u v heven hgram black white a
    (fun U => if root ∈ U then Real.exp (a*anchoredTreeLength (marks ∪ U.image output)) else 0)
    (fun U => by split_ifs <;> positivity)
    (Real.exp (2*a*internal)*firstTreeMarkedSpatialLegs e centre output root (2*a))
    (mul_nonneg (Real.exp_pos _).le (firstTreeMarkedSpatialLegs_nonneg _ _ _ _ _))
  simp only [mul_ite,mul_zero] at h
  apply h
  intro S hS h hh
  obtain ⟨p,hm,hc,hp⟩ := hcover S hS h hh
  apply (firstBulkMarkedExternalWord_output_bound e root p marks hm centre output hc a ha).trans
  change Real.exp (2*a*p.cost)*firstTreeMarkedSpatialLegs e centre output root (2*a) ≤ _
  have hle : Real.exp (2*a*p.cost) ≤
      Real.exp (2*a*firstTreeHistoryCost black white h)*Real.exp (2*a*internal) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hle
    (firstTreeMarkedSpatialLegs_nonneg e centre output root (2*a))

end TiltedIsing.Impl.RG
