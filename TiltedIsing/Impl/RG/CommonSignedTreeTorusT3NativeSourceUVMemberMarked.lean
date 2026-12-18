-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterMarkedEnvelope
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowNorm
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterWindowInputs

/-! # Positive marked budgets on the same tuned member and patch windows -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3
open scoped ENNReal

local instance uvMemberMarkedFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The absolute tuple budget pays the positive source norm on every
finite window. The selected zero-source bound pays the unchanged ordinary
sector when the finite windows exhaust the selected bulk endpoint. -/
theorem uvSource_markedNorms_le_of_absoluteBudget
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x,y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (σ : NNReal) (hσ : 0 < σ) {B : ℝ≥0∞} (hB : B < ⊤) {R : ℝ} (hR : 0 < R) :
    let K := T.packetOne.K T.weight
    let L := T.packetOne.packingSize
    let M := T.packetOne.packing T.weight
    firstBulkSourceMarkedAbsoluteSeries (movingFirstStepMarkedTuple T.split K L M T.sites T.parameter)
      T.spatialWeight T.fieldWeight σ ≤ B →
    (∀ J, MovingFirstStepSourceDoubleSummable T.split K L M T.sites T.parameter R J) →
    (∀ W, firstBulkSourceMarkedNorm
      (fun S m => movingFirstStepMarkedWindowCoefficient T.split K L M T.sites T.parameter S m W)
      T.spatialWeight T.fieldWeight σ ≤ B) ∧
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ ≤ ENNReal.ofReal d + B := by
  intro K L M hAbs hSum
  let E := vacuumPlanarOuterMarkedEnvelope T.split K L M T.sites T.parameter
  obtain ⟨hE,hDom⟩ := vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries
    T.split K L M T.sites T.parameter T.spatialWeight T.fieldWeight σ hσ hB.ne hAbs
  have hWindow (W : Finset HexVertex) :
      firstBulkSourceMarkedNorm
        (fun S m => movingFirstStepMarkedWindowCoefficient T.split K L M T.sites T.parameter S m W)
        T.spatialWeight T.fieldWeight σ ≤ B :=
    (vacuumPlanar_markedNorm_mono_of_norm_le _ E T.spatialWeight T.fieldWeight σ
      (fun S m => hDom S m W)).trans hE
  refine ⟨hWindow, ?_⟩
  have hZero := T.marked
  change firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight 0 ≤ ENNReal.ofReal d at hZero
  rw [firstBulkSourceMarkedNorm_zero] at hZero
  change firstBulkSourceMarkedNorm (movingFirstStepBulkKernel T.split K L M T.sites T.parameter)
    T.spatialWeight T.fieldWeight σ ≤ ENNReal.ofReal d + B
  apply movingFirstStepBulkKernel_markedNorm_le_of_windowBounds
    T.split K L M T.sites T.parameter hR hSum T.spatialWeight T.fieldWeight σ
  · have hIndex : (fun S => T.bulk S 0) =
        movingFirstStepSignedKernel T.split K L M 1 T.sites T.parameter := by
      let signed (ord : LinearOrder FieldOccurrence) : Finset FieldOccurrence → ℂ :=
        letI order := ord
        movingFirstStepSignedKernel T.split K L M 1 T.sites T.parameter
      have he : (fun S => T.bulk S 0) = signed packet8NativeFieldOrder := by
        letI order := packet8NativeFieldOrder
        exact funext (movingFirstStepBulkKernel_zero_index T.split K L M T.sites T.parameter)
      exact he.trans (congrArg signed (show packet8NativeFieldOrder = uvMemberMarkedFieldOrder from rfl))
    rwa [hIndex] at hZero
  · exact Filter.Eventually.of_forall hWindow

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
