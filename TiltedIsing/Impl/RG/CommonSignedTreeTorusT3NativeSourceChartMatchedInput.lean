-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedLocals
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartTrimClass
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- On each positive shell the prepared background and the ordinary
input used by the sourced integration have the same adapted action. -/
theorem nativeState_input_action_eq_prescription_succ_of_finiteAt
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (j : ℕ) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := T.native
    let s := infraredScale D.shell (j + 1)
    let A := movingNativeChart T.outer
    let K := PhysicalT2BulkHistory.normalized A T.compensated (j + 1)
    let L := coefficientRgSampledIntegratedKernel D T.shells T.prescription T.compensated (j + 1)
    letI : JetSamplingKernel := jetF54SamplingKernel D
    K.FiniteAt κ ρ s → L.FiniteAt κ ρ s →
    (K.trim D.shell (j + 1)).FiniteAt κ ρ s → (L.trim D.shell (j + 1)).FiniteAt κ ρ s →
    (sourceRGActionSetoid D (j + 1)).r (PhysicalT2BulkHistory.input A T.compensated (j + 1))
      (sourceRGSourceFreeInput D T.shells T.prescription T.compensated (j + 1)) := by
  intro D s A K L hK hL hTK hTL
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hAct : (sourceRGActionSetoid D (j + 1)).r K L := Quotient.exact (hM.action (j + 1))
  have hTrim := sourceRGAction_sampledTrim_congr_of_finiteAt D (j + 1) hAct hκ hρ hK hL hTK hTL
  let C := JetKernel.localize D.shell.p s (T.prescription.localCoefficients (j + 1))
  have hC : C.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hInput :
      PhysicalT2BulkHistory.input A T.compensated (j + 1) = C.add (K.trim D.shell (j + 1)) := by
    have h := PhysicalT2BulkHistory.input_succ A T.compensated j
    change _ = (JetKernel.localize D.shell.p s
      ((PhysicalT2BulkHistory.prescription A T.compensated).localCoefficients (j + 1))).add
      (K.trim D.shell (j + 1)) at h
    rwa [T.nativeState_localCoefficients_eq_prescription hM (j + 1)] at h
  have hSource :
      sourceRGSourceFreeInput D T.shells T.prescription T.compensated (j + 1) =
        C.add (L.trim D.shell (j + 1)) :=
    sourceRGSampledSourceFreeInput_eq_add_trim D T.shells T.prescription T.compensated (j + 1)
  rw [hInput, hSource]
  intro n a q hq
  cases n with
  | zero =>
    have hOne (U : JetKernel D.shell.p) (a : Fin 1 → JetLeg) (x : Fin 1 → ℤ × ℤ) :
        U.value 1 a x = 0 := U.support 1 a (fun h => by omega) x
    simp only [JetKernel.symbol, hOne, zero_mul, tsum_zero, Finset.sum_const_zero]
  | succ n =>
    rw [hC.symbol_add hTK hκ.le hρ hs, hC.symbol_add hTL hκ.le hρ hs]
    exact congrArg (C.symbol (n + 1) a q + ·) (hTrim (n + 1) a q hq)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
