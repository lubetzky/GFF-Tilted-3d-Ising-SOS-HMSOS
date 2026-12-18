-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneSlotConstBound
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import Mathlib.Tactic

/-! # The weight `ρ` of the plane mass is uniform in the selected chart

Step (b5), scale comparison, uniformity in the chart index.  On the selected packet member the
adapted coordinate map `A` of every chart `packet7C3SelectedChart P i` satisfies
`‖A⁻¹‖ ≤ 8 support` and `‖A‖ ≤ 2 support`, whence `planeSlotConst D * (2 d_*) ≤ 64 ‖pair⁻¹‖²
support²` uniformly in the weight and the dressed parameter `i`.  Consequently one weight `ρ`
at least `planeRhoFloor support` serves the size data of every chart of the member. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters

section Selected

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
  (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)

/-- Two-sided operator bound of the adapted coordinate map of a selected chart: the inverse has
norm at most `8 support` and the map itself at most `2 support`. -/
theorem packet7C3SelectedChart_A_norm_le :
    ‖((packet7C3SelectedChart P i).A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 8 * support ∧
      ‖((packet7C3SelectedChart P i).A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ ≤ 2 * support := by
  let O := P.O i.1 i.2
  let F := P.fast i.1
  have hA : O.A = dressedSourceAdaptedCoordinateEquiv F.toSmall i.2 := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(P.chart i.1 i.2).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter i.2)) q =
      dressedSourceAdaptedCoordinateMap F.toSmall i.2 q
    rw [show F.toSmall.sourceParameter i.2 = i.2 from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hmatrix : (dressedSourceChartControl F.source).matrixBound ≤ support :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le).trans
      ((P.support_eq i.1).le)
  constructor
  · change ‖O.A.symm.toContinuousLinearMap‖ ≤ 8 * support
    rw [hA]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le _ _).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl F.source).matrixBound) ≤ 8 * support
    linarith only [hmatrix]
  · change ‖O.A.toContinuousLinearMap‖ ≤ 2 * support
    rw [hA]
    have hm' : (dressedSourceChartControl F.toSmall.source).matrixBound ≤ support := hmatrix
    exact (F.toSmall.adaptedCoordinateEquiv_norm_le i.2).trans (by linarith only [hm'])

/-- **Uniform scale comparison.**  On the selected member the slot constant times `2 d_*` is
bounded by `64 ‖pair⁻¹‖² support²`, independently of the weight and the dressed parameter. -/
theorem planeSlotConst_selected_le :
    planeSlotConst (packet7C3SelectedChart P i) *
        (2 * (packet7C3SelectedChart P i).shell.dStar.val) ≤
      64 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
        support ^ 2 := by
  obtain ⟨h1, h2⟩ := packet7C3SelectedChart_A_norm_le P i
  refine (planeSlotConst_mul_le _).trans ?_
  have ha : 0 ≤ 4 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 :=
    by positivity
  calc 4 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
        ‖((packet7C3SelectedChart P i).A.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖ *
        ‖((packet7C3SelectedChart P i).A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
      ≤ 4 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
          (8 * support) * (2 * support) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 ha) h2 (norm_nonneg _)
          (mul_nonneg ha ((norm_nonneg _).trans h1))
    _ = _ := by ring

end Selected

/-- The floor of the weight `ρ`: the square of `max 1 (64 ‖pair⁻¹‖² support²)`. -/
@[expose] noncomputable def planeRhoFloor (support : ℝ) : ℝ :=
  (max 1 (64 * ‖(referencePairCoordinates.symm : (ℝ × ℝ) →L[ℝ] ReferenceSamplingPlane)‖ ^ 2 *
    support ^ 2)) ^ 2

theorem planeRhoFloor_pos (support : ℝ) : 0 < planeRhoFloor support := by
  unfold planeRhoFloor
  exact pow_pos (lt_max_of_lt_left one_pos) 2

/-- **Uniformity of `ρ` in the chart index.**  For every `ρ` at least `planeRhoFloor support` the
premise `(max 1 (planeSlotConst D * (2 d_*)))^2 ≤ ρ` of `planeLabelSizeData_of_planeWords` holds
at every selected chart of the member. -/
theorem planeSlotConst_selected_sq_le {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {ρ : ℝ} (hρ : planeRhoFloor support ≤ ρ) :
    (max 1 (planeSlotConst (packet7C3SelectedChart P i) *
      (2 * (packet7C3SelectedChart P i).shell.dStar.val))) ^ 2 ≤ ρ := by
  refine le_trans ?_ hρ
  unfold planeRhoFloor
  exact pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _))
    (max_le_max le_rfl (planeSlotConst_selected_le P i)) 2

/-- The size data of the ordinary sector of the plane words at every selected chart, with one
weight `ρ ≥ planeRhoFloor support` for all charts, scales and depths. -/
theorem planeLabelSizeData_of_selectedPlaneWords
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (j : ℕ) {κ ρ : ℝ} (hκ : 0 ≤ κ)
    (hρ : planeRhoFloor support ≤ ρ)
    (hlen : ∀ l x, (labels.directions 0 l x).length ≤ 2)
    (Wd : NativePositionPlaneWords labels κ ρ ((2 : ℝ) ^ j)⁻¹) :
    PlaneLabelSizeData (packet7C3SelectedChart P i) (labels.degree 0) (labels.directions 0)
      (Wd 0).val (2 * infraredScale (packet7C3SelectedChart P i).shell j) :=
  planeLabelSizeData_of_planeWords (packet7C3SelectedChart P i) labels j hκ
    ((planeRhoFloor_pos support).trans_le hρ) hlen Wd (planeSlotConst_selected_sq_le P i hρ)

end TiltedIsing.Impl.Reference.Packet7R1
