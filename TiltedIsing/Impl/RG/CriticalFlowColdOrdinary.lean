-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowColdEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectedOrdinaryMass
import Mathlib.Tactic

/-! # The strong ordinary endpoint budget on the cold matching ball -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

local instance packetFourColdOrdinaryOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The full corrected kernel remains of cold size at the spatial
weight required by the first positive original trim. Here `κ` may be
chosen as the stronger weight `√2 * C.κ`; it is spent in the outer
marked-to-jet map and the correction pairing (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_coldOrdinary_of_markedAndChartBudget
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (ε : ConditionalRGDegreeParameter) (a c κ : {x : ℝ // 0 < x})
    {η ρ c₁ cΓ M d : ℝ} (hs : s.val ≤ 1) (hη : 0 < η)
    (hspace : 2*κ.val*Real.sqrt s.val + η ≤ a.val) (hc : 4/ε.val ≤ c.val)
    (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (hy : ‖y.val‖ ≤ M*d) (hGram : (2 : ℝ)^(-(1/2 : ℝ)) + 4*(Real.sqrt cΓ/ρ) ≤ 1)
    (hMark : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (P.K i) P.packingSize
      (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d) :
    let O := P.O i y
    let G := physicalNativeShellChart (movingNativeChart O)
    let A := 16*(1+4/η^2+24/η^4)*(s.val^2)⁻¹
    let L := 6*ρ^2+ρ^4
    let x := (A+L*M)*d
    JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ.val
      (infraredScale O.shell 0) c₁ cΓ →
    (c₁/cΓ)*x ≤ 1 →
    let V := physicalNativeUVBulkKernel O
      (physicalT2OuterInput Q P i y sites a c (hMark.trans_lt ENNReal.ofReal_lt_top))
    V.normAt κ.val ρ (infraredScale G.shell 0) ≤
      ENNReal.ofReal (((6+4*jetKernelOneStepSelfConstant*(Real.sqrt cΓ/ρ)^2)*(A+L*M))*d) := by
  intro O G A L x hShell hSmall V
  have hScale : O.shell.dStar = s := (P.chart i y).1
  have hOuterScale : infraredScale O.shell 0 = O.shell.dStar.val := by rw [infraredScale,pow_zero,div_one]
  have hRaw : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites y) a c ≤ ENNReal.ofReal d := by
    simpa only [firstBulkSourceMarkedNorm_zero,movingFirstStepBulkKernel_zero_index] using hMark
  let hp := physicalT2_nativeSeparated O
  let hK := (hRaw.trans_lt ENNReal.ofReal_lt_top).ne
  have hInput := physicalNativeUVOuterInput_norm_le_of_anchored Q P.packingSize (P.packing i)
    sites (P.K i) y O a c hp hK ε κ η ρ d (M*d) (hScale.symm ▸ hs) hη
    (by rwa [hScale]) hc hρ.le hρε hd hy hRaw
  let U := physicalT2OuterInput Q P i y sites a c (hMark.trans_lt ENNReal.ofReal_lt_top)
  have hU : U.normAt κ.val ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal x := by
    rw [hOuterScale]
    have hx : (A+L*M)*d = A*d+L*(M*d) := by ring
    rw [show x = A*d+L*(M*d) from hx]
    change (coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
        (movingNativeScale O.shell.dStar) O.shell.p hp hK).toJetKernel O.shell.dStar.val y.val).normAt
        κ.val ρ O.shell.dStar.val ≤ _
    simpa only [hScale] using hInput
  have hx : 0 ≤ x := by dsimp only [x,A,L]; positivity
  have h := physicalNativeUVBulkKernel_normAt_le_of_outerNorm O U hShell hρ hGram hx hU hSmall
  change V.normAt κ.val ρ (infraredScale G.shell 0) ≤ _ at h
  exact h.trans (le_of_eq (congrArg ENNReal.ofReal (by dsimp only [x]; ring)))

end TiltedIsing.Impl.RG.Packet3
