-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyContractions
public import TiltedIsing.Impl.RG.FirstStepFamilyPatch
public import TiltedIsing.Impl.RG.FirstTreesWeightedPatchEdges
import Mathlib.Tactic

/-! # Common physical edges for a cutoff class

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. The actual selected-matrix contractions are controlled
by the class envelope. The weighted edge and its row mass are chosen
before the member, and keep both contraction orientations.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

variable {ι : Type*} {C : FirstStepFamilyConstants}

private theorem reversed_sum (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ)
    (R : Finset (Fin 3)) (x : ℤ × ℤ) :
    (∑ r : Fin 3, if r ∈ R then
      ((![w.c,w.b,w.a] r : ℝ) : ℂ)*f (fatPatternSymbolNeighbor x r.rev) else 0) =
    ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => r.rev ∈ R),
      (fatPatternSymbolWeight w r : ℂ)*f (fatPatternSymbolNeighbor x r) := by
  simp only [Finset.sum_filter,Fin.sum_univ_three]
  norm_num [Fin.rev,fatPatternSymbolWeight]
  ring

/-- The actual selected column has the class envelope at its physical anchor. -/
theorem firstStepFamilyPatchCovariance_majorant {n t : ℕ} (S : SelectedPatchSupport n t)
    (D : FirstStepFamilyData ι C) (member : ι) (i : Fin n) (y : ℤ × ℤ) :
    ‖firstStepFamilyCovariance D.covariance D.weights member
      (firstNodePatchForm S D.weights i) y‖ ≤
      D.envelope ((firstTreePatchBlackPosition S i).1-y) := by
  rw [firstStepFamilyPatchForm_covariance]
  by_cases hi : S.patch i = none
  · rw [firstIntegrationPatch_column_complement S D.weights i _ hi]
    simpa [firstTreePatchBlackPosition,hi] using
      D.ordinary_le member (selectedPatchFourierCoord (-S.black i)-y)
  have heq : (∑ j, selectedPatchMatrix S D.weights j i * D.covariance.kernel member
      (selectedPatchFourierCoord (-S.black j)-y)) =
      firstStepFamilyBlackKernel S D.weights (D.covariance.kernel member) i
        (firstBalanceBlackCentre S i-y) := by
    simp only [firstStepFamilyBlackKernel,sub_sub_cancel]
  rw [heq,firstStepFamilyBlackKernel_patch S D.weights _ i hi]
  let J := Finset.univ.filter (fun r : Fin 3 => r.rev ∈ selectedPatchDirections S.dual i)
  have hb : ∀ r ∈ J, ‖(fatPatternSymbolWeight D.weights r : ℂ)‖ ≤ 1 := by
    intro r _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (fatPatternSymbolWeight_bounds D.weights r).1]
    exact (fatPatternSymbolWeight_bounds D.weights r).2
  have h := D.restricted_le member J (fun r => (fatPatternSymbolWeight D.weights r : ℂ)) hb
    (selectedPatchFourierCoord (-S.white i)-y)
  simp only [firstBalanceBlackCentre,ite_eq_right hi,
    firstTreePatchBlackPosition,firstTreePatchWhitePosition]
  simp_rw [planeEdgeWeight_neighbor]
  rw [reversed_sum]
  exact h

/-- Symmetric common edge before paying the two contraction orientations. -/
noncomputable def firstStepFamilyPatchEdges (D : FirstStepFamilyData ι C) (a : ℝ)
    (x y : HexVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (firstIntegrationTreeSpatialWeight a (y.1-x.1)*D.envelope (y.1-x.1)) +
    ENNReal.ofReal (firstIntegrationTreeSpatialWeight a (x.1-y.1)*D.envelope (x.1-y.1))

/-- Both black/white orientations of a contraction edge. -/
noncomputable def firstStepFamilyEndpointEdges (D : FirstStepFamilyData ι C) (a : ℝ)
    (x y : HexVertex) : ℝ≥0∞ := 2*firstStepFamilyPatchEdges D a x y

theorem firstStepFamilyPatchEdges_symm (D : FirstStepFamilyData ι C) (a : ℝ)
    (x y : HexVertex) : firstStepFamilyPatchEdges D a x y = firstStepFamilyPatchEdges D a y x :=
  add_comm _ _

theorem firstStepFamilyEndpointEdges_symm (D : FirstStepFamilyData ι C) (a : ℝ)
    (x y : HexVertex) : firstStepFamilyEndpointEdges D a x y = firstStepFamilyEndpointEdges D a y x := by
  simp only [firstStepFamilyEndpointEdges,firstStepFamilyPatchEdges_symm D a x y]

/-- The actual weighted contraction is bounded by the common physical edge. -/
theorem firstStepFamilyPatchCovariance_weighted_edge {n t : ℕ}
    (S : SelectedPatchSupport n t) (D : FirstStepFamilyData ι C) (member : ι) (a : ℝ)
    (i : Fin n) (y : HexVertex) (blackLabel whiteLabel : Fin 4) :
    ENNReal.ofReal (‖firstStepFamilyCovariance D.covariance D.weights member
      (firstNodePatchForm S D.weights i) y.1‖ *
      Real.exp (a*occurrenceEdgeCost (whiteLabel,y.1)
        (blackLabel,(firstTreePatchBlackPosition S i).1))) ≤
      firstStepFamilyPatchEdges D a y (firstTreePatchBlackPosition S i) := by
  apply le_trans _ (le_add_right le_rfl)
  apply ENNReal.ofReal_le_ofReal
  have hw : Real.exp (a*occurrenceEdgeCost (whiteLabel,y.1)
      (blackLabel,(firstTreePatchBlackPosition S i).1)) =
      firstIntegrationTreeSpatialWeight a ((firstTreePatchBlackPosition S i).1-y.1) := by
    rw [firstTreeOccurrenceEdgeCost_eq]
    have hnorm : ‖firstTreeOccurrencePosition (whiteLabel,y.1) -
        firstTreeOccurrencePosition (blackLabel,(firstTreePatchBlackPosition S i).1)‖ =
        momentumNorm ((((firstTreePatchBlackPosition S i).1.1-y.1.1 : ℤ) : ℝ),
          (((firstTreePatchBlackPosition S i).1.2-y.1.2 : ℤ) : ℝ)) := by
      rw [norm_sub_rev]
      simp [firstTreeOccurrencePosition,Complex.norm_def,Complex.normSq_apply,momentumNorm,
        Int.cast_sub,pow_two]
    rw [hnorm]
    rfl
  rw [hw,mul_comm]
  exact mul_le_mul_of_nonneg_left (firstStepFamilyPatchCovariance_majorant S D member i y.1)
    (Real.exp_pos _).le

end TiltedIsing.Impl.RG
