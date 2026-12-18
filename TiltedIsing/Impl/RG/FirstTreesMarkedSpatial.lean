-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesWeightedHistories
public import TiltedIsing.Impl.RG.FirstTreesSpatialExternal
import Mathlib.Tactic

/-! # Marked spatial contraction bound for actual Berezin coefficients

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The covering traversal may depend on every actual
distinct endpoint history. Its contraction cost is retained inside
the history sum and absorbed in the weighted covariance entries.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The actual marked external convolution budget, with exactly one
leg evaluated at the prescribed output root. -/
@[expose] noncomputable def firstTreeMarkedSpatialLegs {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d)) (b : ℝ) : ℝ :=
  ∑ i : Fin t, (‖e i root‖*Real.exp (b*occurrenceEdgeCost (centre i) (output root))) *
    ∏ j ∈ Finset.univ.erase i, ∑ y, ‖e j y‖ *
      Real.exp (b*occurrenceEdgeCost (centre j) (output y))

theorem firstTreeMarkedSpatialLegs_nonneg {d t : ℕ}
    (e : Fin t → GeneratorSpace d) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d)) (b : ℝ) :
    0 ≤ firstTreeMarkedSpatialLegs e centre output root b := by
  unfold firstTreeMarkedSpatialLegs
  positivity

/-- A history-dependent covering plan charges its actual contraction
length before any independent endpoint relaxation takes place. -/
theorem firstTreeExternalWord_history_spatial_bound {q r d t : ℕ}
    (e : Fin t → GeneratorSpace d) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d))
    (black white : Fin q → FieldOccurrence) (h : ContractionHistory q r)
    (internal a : ℝ) (ha : 0 ≤ a)
    (p : FirstTreeTraversalPlan) (hc : ∀ i, centre i ∈ p.support)
    (hp : p.cost ≤ internal + firstTreeHistoryCost black white h) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ *
        Real.exp (a*anchoredTreeLength (U.image output)) else 0) ≤
      (Real.exp (2*a*internal)*Real.exp (2*a*firstTreeHistoryCost black white h)) *
        firstTreeMarkedSpatialLegs e centre output root (2*a) := by
  apply (firstTreeExternalWord_spatial_rooted_bound e root p centre output hc a ha).trans
  change Real.exp (2*a*p.cost)*firstTreeMarkedSpatialLegs e centre output root (2*a) ≤ _
  apply mul_le_mul_of_nonneg_right _ (firstTreeMarkedSpatialLegs_nonneg _ _ _ _ _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The spatially weighted actual connected Berezin coefficient is
bounded by weighted contraction edges and one marked external leg.
The geometry premise supplies only finite covering traversals; the
tree expansion, residual Gram bound and endpoint relaxation are proved.
In particular the weighted covariance is not required to be Gram. -/
theorem firstTreeActualCumulant_marked_spatial_bound {r m q d t : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : Matrix (Fin m) (Fin m) ℂ)
    (family : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d)
    (u v : Fin q → H)
    (heven : ∀ i, Even (family.words i).length)
    (hgram : ∀ i j, C (b i) (w j) = ⟪u i,v j⟫_ℂ)
    (black white : Fin q → FieldOccurrence) (centre : Fin t → FieldOccurrence)
    (output : Fin (2*d) → FieldOccurrence) (root : Fin (2*d))
    (internal a : ℝ) (ha : 0 ≤ a)
    (hcover : ∀ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∀ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
      ∃ p : FirstTreeTraversalPlan, (∀ i, centre i ∈ p.support) ∧
        p.cost ≤ internal + firstTreeHistoryCost black white h) :
    (∑ U, if root ∈ U then
      ‖(monomialBasis d).coord U (gaussianCovarianceJointCumulant C
        (family.insertion (gaussianPhysicalSourceVectors b w e)))‖ *
        Real.exp (a*anchoredTreeLength (U.image output)) else 0) ≤
      firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a)) *
      (((∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)) *
        Real.exp (2*a*internal) * firstTreeMarkedSpatialLegs e centre output root (2*a)) := by
  let E := ∑ U : Finset (Fin (2*d)), if root ∈ U then
    ‖(monomialBasis d).coord U (ExteriorAlgebra.ιMulti ℂ t e)‖ *
      Real.exp (a*anchoredTreeLength (U.image output)) else 0
  let G := (∏ i, max 1 ‖u i‖)*(∏ j, max 1 ‖v j‖)
  let B := G*Real.exp (2*a*internal)*firstTreeMarkedSpatialLegs e centre output root (2*a)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hB : 0 ≤ B := by
    dsimp [B,G]
    exact mul_nonneg (by positivity) (firstTreeMarkedSpatialLegs_nonneg _ _ _ _ _)
  calc
    _ ≤ firstTreeMarkedMajorant family.blackVertex family.whiteVertex
        (C.submatrix b w) u v * E := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro U hU
      by_cases hr : root ∈ U
      · simp only [hr,ite_true]
        exact mul_le_mul_of_nonneg_right
          (firstTreeExternalCoefficient_norm_le C family b w e heven u v hgram U)
          (Real.exp_pos _).le |>.trans_eq (mul_assoc _ _ _)
      · simp only [hr,ite_false,mul_zero,le_refl]
    _ ≤ ∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
        ∑ h ∈ compatibleContractionHistories S.toList family.blackVertex family.whiteVertex,
          (‖contractionCovarianceProduct (C.submatrix b w) h‖ *
            Real.exp (2*a*firstTreeHistoryCost black white h))*B := by
      unfold firstTreeMarkedMajorant
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro h hh
      obtain ⟨p,hc,hp⟩ := hcover S hS h hh
      have hext := firstTreeExternalWord_history_spatial_bound e centre output root
        black white h internal a ha p hc hp
      have hg := firstTreeResidualGramWeight_le_completed u v h
      have hres : 0 ≤ firstTreeResidualGramWeight u v h := by
        unfold firstTreeResidualGramWeight
        positivity
      have hmul := mul_le_mul hg hext hE (by positivity)
      have hfinal := mul_le_mul_of_nonneg_left hmul
        (norm_nonneg (contractionCovarianceProduct (C.submatrix b w) h))
      convert hfinal using 1 <;> simp only [B,G,E] <;> ring
    _ ≤ firstTreeEndpointSum family.blackVertex family.whiteVertex
        (firstTreeWeightedCovariance (C.submatrix b w) black white (2*a))*B := by
      rw [firstTreeEndpointSum,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro S hS
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (firstTreeHistory_weighted_endpoint_bound S.toList family.blackVertex family.whiteVertex
          (C.submatrix b w) black white (2*a)) hB
    _ = _ := rfl

end TiltedIsing.Impl.RG
