-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingDeterminant
import TiltedIsing.Impl.RG.DressedDispersionSourceFixedSpatialContinuity
import Mathlib.Tactic

/-! # Physical chart bounds for the common rescaled coupling window -/

public section

namespace TiltedIsing.Impl.RG

/-- The same forward and inverse operator bounds work for all the
actual physical charts (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalMovingReferenceChart_operatorBounds
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y)) :
    ∃ M I : ℝ, 0 < M ∧ 0 < I ∧
      (∀ y, ‖(D y).A.toContinuousLinearMap‖ ≤ M) ∧
      (∀ y, ‖(D y).A.symm.toContinuousLinearMap‖ ≤ I) := by
  let H := F.toSmall
  let M := 2 * (dressedSourceChartControl H.source).matrixBound
  let I := 2 * (dressedSourceAdaptedLinearLowerConstant H)⁻¹
  have hA (y : DressedSourceParameter F.s₀.val F.bStar) :
      (D y).A = dressedSourceAdaptedCoordinateEquiv H y := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(hchart y).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap (sourceFastSetup F y) q =
      dressedSourceAdaptedCoordinateMap H y q
    have hy : H.sourceParameter y = y := Subtype.ext rfl
    simp [sourceFastSetup, H, physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply, hy]
  refine ⟨M, I, mul_pos two_pos (dressedSourceChartControl H.source).matrixBound_pos,
    mul_pos two_pos (inv_pos.mpr (dressedSourceAdaptedLinearLowerConstant_pos H)), ?_, ?_⟩
  · intro y
    rw [hA]
    exact H.adaptedCoordinateEquiv_norm_le y
  · intro y
    rw [hA]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le H y

/-- A forward operator bound bounds the determinant from above.
This allows a common bound on the physical activity `|Δ_y * u|`
at fixed rescaled activity `|u|` (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalReference_det_le_of_chartNorm
    (D : AdaptedInfraredCutoffData) {M : ℝ} (hM : 0 ≤ M)
    (hA : ‖D.A.toContinuousLinearMap‖ ≤ M) :
    |D.A.toLinearEquiv.toLinearMap.det| ≤ 2 * M ^ 2 := by
  let B := Module.Basis.finTwoProd ℝ
  let A := D.A.toLinearEquiv.toLinearMap.toMatrix B B
  have hB (j : Fin 2) : ‖B j‖ = 1 := by
    fin_cases j <;> simp [B, Module.Basis.finTwoProd, LinearEquiv.finTwoArrow, Prod.norm_def]
  have hentry (i j : Fin 2) : |A i j| ≤ M := by
    have h : ‖D.A (B j)‖ ≤ M := by
      exact (D.A.toContinuousLinearMap.le_opNorm (B j)).trans
        (by rwa [hB, mul_one])
    dsimp only [A]
    rw [LinearMap.toMatrix_apply]
    change |B.repr (D.A (B j)) i| ≤ M
    fin_cases i
    · exact (norm_fst_le (D.A (B j))).trans h
    · exact (norm_snd_le (D.A (B j))).trans h
  rw [← LinearMap.det_toMatrix B]
  change |A.det| ≤ _
  rw [Matrix.det_fin_two]
  calc
    _ ≤ |A 0 0| * |A 1 1| + |A 0 1| * |A 1 0| := by
      simpa only [abs_mul] using abs_sub (A 0 0 * A 1 1) (A 0 1 * A 1 0)
    _ ≤ M * M + M * M :=
      add_le_add (mul_le_mul (hentry 0 0) (hentry 1 1) (abs_nonneg _) hM)
        (mul_le_mul (hentry 0 1) (hentry 1 0) (abs_nonneg _) hM)
    _ = _ := by ring

end TiltedIsing.Impl.RG
