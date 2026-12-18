-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CriticalFlowMatchedSampledReadout
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # Continue the matched prefix after the action comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The original successor's normalized locals agree with the matched
ones once the two untrimmed actions agree at this step. The mass uses
the outer units of the original chart and the slope loses exactly its
one reference kinetic jet. -/
theorem physicalPacketFour_originalLocal_eq_of_matchedAction
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (hV : V.PhysicalReal) (H : SourceCriticalHistory) (hH : SourceCriticalHistoryReal H)
    (hStep : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta (physicalNativeShellChart A) V) H)
    (j : ℕ) :
    let D := physicalNativeShellChart A
    let D' := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ (k : ℕ) := 1 + (R.z (k+1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let g := criticalCausalShells D' (criticalMatchingShell D' (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    PhysicalT2BulkHistory.divisor A V j = ζ j →
    Quotient.mk (sourceRGActionSetoid D (j+1)) (PhysicalT2BulkHistory.normalized A V (j+1)) =
      coefficientRgSampledIntegratedAction D g (criticalOuterHistory P) V (j+1) →
    (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
      (criticalOuterHistory P).localCoefficients (j+1) := by
  intro D D' R ζ P g hζ hAct
  let C := physicalKernelChart A false
  let u := PhysicalT2BulkHistory.state A V j
  let u' := PhysicalT2BulkHistory.state A V (j+1)
  let B := PhysicalT2BulkHistory.raw A V j
  let N := PhysicalT2BulkHistory.normalized A V (j+1)
  let U := coefficientRgSampledIntegratedKernel D g (criticalOuterHistory P) V (j+1)
  let s := infraredScale D.shell (j+1)
  let L := B.localReadout s
  let L₀ := U.localReadout s
  let L₁ := U.localReadout (infraredScale D'.shell (j+1))
  let z := KernelChart.z u'.1
  have hz : z = (R.z (j+1) : ℂ) := add_left_cancel hζ
  have hLast : (u'.1 (Fin.last (j+1))).1 = C.readAtRatio (j := j) B z := by
    let z₀ := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    have hu : u'.1 = Fin.snoc u.1 (C.readAtRatio (j := j) B z₀,z₀) := rfl
    rw [hu,Fin.snoc_last]
    have h := KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u
    change z = z₀ at h
    rw [h]
  have hN : N = B.normalize (ζ j) := by
    change B.normalize (PhysicalT2BulkHistory.divisor A V j) = _
    rw [hζ]
  have hL : N.localReadout s = L₀ := congrArg (fun Q : SourceRGAction D (j+1) => Q.localPart) hAct
  have hRead := (JetKernel.localReadout_normalize B (ζ j) s)
  rw [← hN,hL] at hRead
  obtain ⟨hMass,hSlope,hQuartic⟩ := physicalPacketFour_sampledLocal_eq_of_forwardStep D V hV H hH hStep j
  have hHalf : infraredScale D'.shell (j+1) = s/2 := by
    dsimp only [D',s]
    rw [criticalHalfCutoff_scale,infraredScale_succ]
  have hPhys : (PhysicalT2BulkHistory.prescription A V).localCoefficients (j+1) =
      ⟨fun w => L.nu w / (ζ j),
        fun w k => (L.slope w k - z * C.unitJet w k) / (ζ j), L.quartic / (1+z)^2⟩ := by
    change (⟨fun w => (u'.1 (Fin.last (j+1))).1.1 w / (PhysicalT2BulkHistory.divisor A V j),
      fun w k => (u'.1 (Fin.last (j+1))).1.2.1 w k / (PhysicalT2BulkHistory.divisor A V j),
      (u'.1 (Fin.last (j+1))).1.2.2⟩ : JetLocalCoefficients) = _
    rw [hLast, hζ]
    rfl
  rw [hPhys]
  congr 1
  · funext w
    have hm := congrFun (congrArg Prod.fst hRead) w
    change L₀.nu w = (ζ j)⁻¹ * L.nu w at hm
    have he := congrFun hMass w
    change L₁.nu w = (P.localCoefficients (j+1)).nu w at he
    change L.nu w / ζ j = (P.localCoefficients (j+1)).nu w / 2
    change (U.localReadout (infraredScale D'.shell (j+1))).nu w = _ at he
    rw [hHalf,criticalComplexLocalReadout_halfScale_mass] at he
    rw [← he]
    calc
      _ = (ζ j)⁻¹ * L.nu w := by ring
      _ = L₀.nu w := hm.symm
      _ = _ := by ring
  · funext w k
    have hv := congrFun (congrFun (congrArg (fun v : JetFlowLocalVector => v.2.1) hRead) w) k
    change L₀.slope w k = (ζ j)⁻¹ * L.slope w k at hv
    have hw := hSlope w k
    change L₀.slope w k - (R.z (j+1) : ℂ) * C.unitJet w k / ζ j =
      (P.localCoefficients (j+1)).slope w k at hw
    change _ = (P.localCoefficients (j+1)).slope w k
    rw [← hw,hv,hz]
    ring
  · have hq := congrArg (fun v : JetFlowLocalVector => v.2.2) hRead
    change L₀.quartic = (ζ j)⁻¹^2 * L.quartic at hq
    change L₀.quartic = (P.localCoefficients (j+1)).quartic at hQuartic
    change _ = (P.localCoefficients (j+1)).quartic
    rw [← hQuartic,hq,hz]
    change _ / ζ j ^ 2 = _
    rw [div_eq_mul_inv,inv_pow,mul_comm]

end TiltedIsing.Impl.RG.Packet3
