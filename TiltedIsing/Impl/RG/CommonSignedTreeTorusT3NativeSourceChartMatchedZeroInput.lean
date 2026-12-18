-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedInput
import TiltedIsing.Impl.RG.JetKernelClassOperations
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The unsampled physical UV input and the sampled seed have the
same adapted slow-field action. Both preparations start from the same
corrected endpoint and its matched local data. -/
theorem nativeState_input_action_eq_prescription_zero_of_finiteAt
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    let D := T.native
    let s := infraredScale D.shell 0
    let A := movingNativeChart T.outer
    let V := T.compensated
    letI : JetSamplingKernel := jetF54SamplingKernel D
    V.FiniteAt κ ρ s → (V.trim D.shell 0).FiniteAt κ ρ s →
    (sourceRGActionSetoid D 0).r (PhysicalT2BulkHistory.input A V 0)
      (sourceRGSourceFreeInput D T.shells T.prescription V 0) := by
  intro D s A V hV hTrim
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hInit : PhysicalT2BulkHistory.input A V 0 = V := physicalT2_firstInput A V _
  have hSource :
      sourceRGSourceFreeInput D T.shells T.prescription V 0 =
        (JetKernel.localize D.shell.p s (T.prescription.localCoefficients 0)).add
          (V.trim D.shell 0) :=
    sourceRGSampledSourceFreeInput_eq_add_trim D T.shells T.prescription V 0
  have hLocal := T.nativeState_localCoefficients_eq_prescription hM 0
  change V.localReadout s = T.prescription.localCoefficients 0 at hLocal
  rw [hInit, hSource, ← hLocal]
  let J := JetKernel.localize D.shell.p s (V.localReadout s)
  have hJ : J.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hSub := sourceRGAction_sampledTrim_eq_subtraction_of_finiteAt D 0 V hκ hρ hV hTrim
  intro n a q hq
  cases n with
  | zero =>
    have hOne (U : JetKernel D.shell.p) (a : Fin 1 → JetLeg) (x : Fin 1 → ℤ × ℤ) :
        U.value 1 a x = 0 := U.support 1 a (fun h => by omega) x
    simp only [JetKernel.symbol, hOne, zero_mul, tsum_zero, Finset.sum_const_zero]
  | succ n =>
    change V.symbol (n + 1) a q = (J.add (V.trim D.shell 0)).symbol (n + 1) a q
    rw [hJ.symbol_add hTrim hκ.le hρ hs, hSub _ _ _ hq,
      hV.symbol_add (hJ.smul (-1)) hκ.le hρ hs, JetKernel.symbol_smul]
    ring

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
