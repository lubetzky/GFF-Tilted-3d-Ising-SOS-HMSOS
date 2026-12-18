-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWeightedGram

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumPatchGram
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumHistoryMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumBlocks
import Mathlib.Tactic

/-! # Absolute bare histories on finite tuples of actual planar patches -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory Matrix Lozenge Weak51
open scoped InnerProductSpace

/-- A weight in the selected propagator product is compatible with
the original full patch determinant and the absorbed residual pairing. -/
theorem vacuumPlanar_absorbedWeightedHistoryMass_of_localMass
    {C₀ : FirstStepFamilyConstants} {q r : ℕ} {n t : Fin (r+1) → ℕ}
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (cutoff : Fin 2)
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₀)
    (hD : ∀ x, D.covariance.kernel z x = dressedSourceFastSpatialMatrixElement F z x)
    (u : ℝ) (W : HexCoord → CorrectGramSpace) (B : CorrectGramBlackForm → CorrectGramSpace)
    (hGram : FirstStepFamilyGramRepresentation D.covariance D.weights z (3*C₀.ordinaryMass) u W B)
    (P : ∀ v, SelectedPatchSupport (n v) (t v))
    (white black : Fin q ≃ Σ v, Fin (n v)) (weighted : HexCoord → ℂ) (M : ℝ) (hM : 0 ≤ M) :
    let g w := physicalTorusUVLocalCorrection (sourceFastSetup F z) O cutoff w
    let μ : Measure (ℝ × ℝ) := volume.prod volume
    let vb (i : Fin q) := (white i).1
    let vw (j : Fin q) := (black j).1
    let x (i : Fin q) := torusFirstStepModeCoordinates ((P (vb i)).white (white i).2)
    let y (j : Fin q) := torusFirstStepModeCoordinates ((P (vw j)).black (black j).2)
    let C : Matrix (Fin q) (Fin q) ℂ := fun i j => physicalVacuumNativeLatticeRow F z O cutoff (x i - y j)
    let Cw : Matrix (Fin q) (Fin q) ℂ := fun i j => weighted (x i - y j)
    let L := Real.sqrt (1 + u ^ 2 + 2 * M)
    let R (j : Fin q) := Real.sqrt ((max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖) ^ 2 + 18 * M)
    (∀ w, Integrable (g w) μ) →
    (∀ w, ((2 * Real.pi) ^ 2)⁻¹ * (∫ q, ‖g w q‖ ∂μ) ≤ M) →
    (∑ S ∈ wickSpanningTrees (V := Fin (r+1)),
      ∑ h ∈ compatibleContractionHistories S.toList vb vw,
        ‖contractionCovarianceProduct Cw h‖ * ‖outerResidualIntegral S vb vw h C‖) *
      (∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖) ≤
      firstTreeEndpointSum vb vw Cw * (((∏ _i : Fin q, L) * ∏ j, R j) * Real.exp (2 * r)) := by
  classical
  intro g μ vb vw x y C Cw L R hg hmass
  obtain ⟨U,hU,hRR⟩ := vacuumPlanar_absorbedPatch_gram_of_localMass F z O cutoff D hD u W B hGram
    M hM hg hmass
  choose U' hinner hU' using (fun v => hRR (P v))
  let A₀ := vacuumPlanarBlockPatch P D.weights
  let C₀' : Matrix (Σ v, Fin (n v)) (Σ v, Fin (n v)) ℂ :=
    fun i j => physicalVacuumNativeLatticeRow F z O cutoff
      (torusFirstStepModeCoordinates ((P i.1).white i.2) -
        torusFirstStepModeCoordinates ((P j.1).black j.2))
  let A : Matrix (Fin q) (Fin q) ℂ := A₀.submatrix black black
  have hA (i j : Fin q) (hij : vw i ≠ vw j) : A i j = 0 := by
    simp only [A, A₀, Matrix.submatrix_apply, vacuumPlanarBlockPatch, Matrix.blockDiagonal'_apply]
    exact dite_eq_right (show (black i).1 ≠ (black j).1 from hij)
  have hrows (i : Fin q) : ∑ j, ‖A i j‖ ^ 2 ≤ 3 := by
    rw [show (∑ j, ‖A i j‖ ^ 2) = ∑ j, ‖A₀ (black i) j‖ ^ 2 from
      black.sum_comp (fun j => ‖A₀ (black i) j‖ ^ 2)]
    exact vacuumPlanarBlockPatch_row_sq_le P D.weights (black i)
  have hdet : ‖A.det‖ = ∏ v, ‖(selectedPatchMatrix (P v) D.weights).det‖ := by
    rw [show A.det = A₀.det from Matrix.det_submatrix_equiv_self _ _,
      vacuumPlanarBlockPatch_det, norm_prod]
  let U₁ (i : Fin q) := U ((P (vb i)).white (white i).2)
  let U₂ (j : Fin q) := U' (vw j) (black j).2
  have hCA : C * A = (C₀' * A₀).submatrix white black := by
    change C₀'.submatrix white black * A₀.submatrix black black = _
    rw [Matrix.submatrix_mul_equiv]
  have hi (i j : Fin q) : (C * A) i j = ⟪U₁ i, U₂ j⟫_ℂ := by
    rw [hCA, Matrix.submatrix_apply]
    change (C₀' * vacuumPlanarBlockPatch P D.weights) (white i) ⟨(black j).1,(black j).2⟩ = _
    rw [vacuumPlanarBlockPatch_mul_apply]
    exact hinner (vw j) ((P (vb i)).white (white i).2) (black j).2
  have hcap₁ (i : Fin q) : max 1 ‖U₁ i‖ ≤ L := by
    have hp : 0 ≤ 1 + u ^ 2 + 2 * M := by positivity
    exact max_le ((Real.le_sqrt (by norm_num) hp).mpr (by nlinarith [sq_nonneg u]))
      ((Real.le_sqrt (norm_nonneg _) hp).mpr (hU _))
  have hcap₂ (j : Fin q) : max 1 ‖U₂ j‖ ≤ R j := by
    let a := max 1 ‖B (firstNodePatchForm (P (vw j)) D.weights (black j).2)‖
    have ha : 1 ≤ a := le_max_left _ _
    have hp : 0 ≤ a ^ 2 + 18 * M := by positivity
    exact max_le ((Real.le_sqrt (by norm_num) hp).mpr (by nlinarith))
      ((Real.le_sqrt (norm_nonneg _) hp).mpr (hU' (vw j) (black j).2))
  rw [← hdet]
  exact vacuumPlanar_weightedHistoryMass_mul_patch_le_of_gram vb vw C A Cw hA hrows U₁ U₂ hi _ _ hcap₁ hcap₂

end TiltedIsing.Impl.RG.Packet3

