-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVZeroImageMember

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Transfer Weak51
open scoped ENNReal

local instance stoppedProductionFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The cutoff-zero production identity can use the norm weights of its
own plane activity estimate. Changing those weights preserves the ordered
endpoint, including the compensated empty child. -/
theorem correctedSource_eq_imageProductionEndpoint_of_normWeights
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (a c : {v : ℝ // 0 < v})
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter) a c ≠ ⊤) :
    let O := T.outer
    let V := (movingFirstStepPhysicalInteraction T.split T.packetOne.packingSize
      (T.packetOne.packing T.weight) (T.packetOne.K T.weight) T.parameter T.sites
      a c (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O) hK).toJetKernel
    let U : SourceWord → Raw := fun
      | [] => (coefficientRgCompensatedInitialInteraction V O.shell.dStar.val T.parameter.val).value
      | f :: fs => firstStepOrderedSourceEndpoint T.bulk O.shell.p (f,fs)
    T.correctedSource = physicalNativeUVBulkSource O U := by
  intro O V U
  have hBase := T.marked_lt_top
  rw [firstBulkSourceMarkedNorm_zero] at hBase
  have hKt : anchoredKernelNorm (movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
      T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter)
        T.spatialWeight T.fieldWeight ≠ ⊤ := by
    have hKernel : (fun S => T.bulk S 0) =
        movingFirstStepSignedKernel T.split (T.packetOne.K T.weight)
          T.packetOne.packingSize (T.packetOne.packing T.weight) 1 T.sites T.parameter :=
      funext (movingFirstStepBulkKernel_zero_index T.split (T.packetOne.K T.weight)
        T.packetOne.packingSize (T.packetOne.packing T.weight) T.sites T.parameter)
    rw [hKernel] at hBase
    exact hBase.ne
  rw [T.correctedSource_eq_imageProductionEndpoint hKt]
  congr 1

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
