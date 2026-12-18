-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartMatchedDivisor
import TiltedIsing.Impl.RG.CriticalFlowMatchedSampledReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The physical and sampled preparations insert the same local coefficients
on the matched trajectory, with the mass expressed in the outer units. -/
theorem nativeState_localCoefficients_eq_prescription
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched) (j : ℕ) :
    (PhysicalT2BulkHistory.prescription (movingNativeChart T.outer) T.compensated).localCoefficients j =
      T.prescription.localCoefficients j := by
  let A := movingNativeChart T.outer
  let D := T.native
  let V := T.compensated
  let s := infraredScale D.shell
  let ζ := PhysicalT2BulkHistory.divisor A V
  let P := sourceCriticalPrescribedHistory T.history
    (fun k => 1 + (T.normalization.z (k + 1) : ℂ))
  have hUnits (K : JetKernel D.shell.p) (k : ℕ) :
      K.localReadout (s k) =
        ((criticalOuterHistory ⟨fun l => K.localReadout
          (infraredScale (criticalHalfCutoff D).shell l), ζ⟩).localCoefficients k) := by
    simp only [criticalOuterHistory, criticalHalfCutoff_scale, infraredScale_succ]
    simp only [JetKernel.localReadout, JetLocalCoefficients.mk.injEq, and_true]
    funext w
    change _ / (s k : ℂ) = _ / ((s k / 2 : ℝ) : ℂ) / 2
    push_cast
    ring
  cases j with
  | zero =>
    change V.localReadout (s 0) = (criticalOuterHistory P).localCoefficients 0
    rw [hUnits]
    change { T.initialReadout with nu := fun w => T.initialReadout.nu w / 2 } = _
    rw [hM.initial_readout]
    rfl
  | succ j =>
    let C := physicalKernelChart A false
    let u := PhysicalT2BulkHistory.state A V j
    let z := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    let B := PhysicalT2BulkHistory.raw A V j
    let L := B.localReadout (s (j + 1))
    let K := PhysicalT2BulkHistory.normalized A V (j + 1)
    let U := coefficientRgSampledIntegratedKernel D T.shells T.prescription V (j + 1)
    have hζ : ζ j = 1 + z :=
      congrArg (1 + ·) (KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u)
    have hz : z = (T.normalization.z (j + 1) : ℂ) :=
      (KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u).symm.trans
        (T.nativeState_ratio_eq hM (j + 1))
    have hread := congrArg SourceRGAction.localPart (hM.action (j + 1))
    change K.localReadout (s (j + 1)) = U.localReadout (s (j + 1)) at hread
    have hOut := JetKernel.localReadout_normalize B (ζ j) (s (j + 1))
    change jetFlowLocalEncode (K.localReadout (s (j+1))) =
      jetFlowLocalNormalize (ζ j) (jetFlowLocalEncode L) at hOut
    let Lh := U.localReadout (infraredScale (criticalHalfCutoff D).shell (j + 1))
    obtain ⟨hNu, hSlope, hQuartic⟩ :=
      physicalPacketFour_sampledLocal_eq_of_forwardStep D V hM.endpoint_real T.history
        hM.history_real hM.forward j
    change Lh.nu = (P.localCoefficients (j + 1)).nu at hNu
    change ∀ w i, Lh.slope w i - (T.normalization.z (j + 1) : ℂ) *
      C.unitJet w i / T.prescription.normalization j =
      (P.localCoefficients (j + 1)).slope w i at hSlope
    change Lh.quartic = (P.localCoefficients (j + 1)).quartic at hQuartic
    have hStored :
        (PhysicalT2BulkHistory.state A V (j + 1)).1 (Fin.last (j + 1)) =
          (C.readAtRatio (j := j) B z, z) := by
      change Fin.snoc (α := fun _ => JetFlowLocalVector × ℂ) u.1 (C.readAtRatio (j := j) B z, z) (Fin.last (j + 1)) = _
      exact Fin.snoc_last _ _
    let stored := (PhysicalT2BulkHistory.state A V (j + 1)).1 (Fin.last (j + 1))
    change JetLocalCoefficients.mk (fun w => stored.1.1 w / ζ j)
      (fun w i => stored.1.2.1 w i / ζ j) stored.1.2.2 = _
    dsimp only [stored]
    simp only [hStored, KernelChart.readAtRatio]
    change JetLocalCoefficients.mk (fun w => L.nu w / ζ j)
      (fun w i => (L.slope - z • C.unitJet) w i / ζ j)
      (L.quartic / (1 + z) ^ 2) = (criticalOuterHistory P).localCoefficients (j + 1)
    simp only [criticalOuterHistory]
    rw [← hζ, ← hNu, ← hQuartic]
    have hU := hUnits U (j + 1)
    rw [hread, hU] at hOut
    have hm := congrArg Prod.fst hOut
    have hs := congrArg (fun v : JetFlowLocalVector => v.2.1) hOut
    have hq := congrArg (fun v : JetFlowLocalVector => v.2.2) hOut
    rw [JetLocalCoefficients.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · funext w
      simpa only [jetFlowLocalEncode, jetFlowLocalNormalize, criticalOuterHistory, div_eq_mul_inv,
        Pi.smul_apply, smul_eq_mul, mul_comm] using (congrFun hm w).symm
    · funext w i
      have h := congrFun (congrFun hs w) i
      change Lh.slope w i = (ζ j)⁻¹ * L.slope w i at h
      rw [← hSlope w i, ← hz, ← T.nativeState_divisor_eq_prescription hM j, h]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    · simpa only [jetFlowLocalEncode, jetFlowLocalNormalize, criticalOuterHistory,
        div_eq_mul_inv, inv_pow, mul_comm] using hq.symm

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
