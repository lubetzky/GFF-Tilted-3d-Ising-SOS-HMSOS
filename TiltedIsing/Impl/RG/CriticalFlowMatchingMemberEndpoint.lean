-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowMatchingEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
import Mathlib.Tactic

/-! # The cold matching budget at the once-corrected endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Dimers Lozenge
open scoped ENNReal

local instance packetFourMatchingMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The zero word of the supplied signed first step controls the original
uncompensated kernel. After the cutoff correction the compensator is
still the sole linear term in the moving parameter. The input cap is on
the compensated kernel, and the output bound subtracts the compensator
before reading the mass, slope or quartic (the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFour_correctedRemainder_le_of_markedBudget
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord)
    (ε : ConditionalRGDegreeParameter) (a c κ : {x : ℝ // 0 < x})
    {η ρ c₁ cΓ d Y : ℝ}
    (hs : s.val ≤ 1) (hη : 0 < η) (hspatial : 2 * κ.val * Real.sqrt s.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hd : 0 ≤ d) (hy : ‖y.val‖ ≤ Y)
    (hR : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hMarked : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤ ENNReal.ofReal d) :
    let O := P.O i y
    let u := infraredScale O.shell 0
    let A := 16 * (1 + 4 / η^2 + 24 / η^4) * (u^2)⁻¹
    let x := A * d + (6 * ρ^2 + ρ^4) * Y
    let J := JetKernel.localize O.shell.p u (coefficientRgCompensatingJet y.val)
    JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ.val u c₁ cΓ →
    (c₁/cΓ) * x ≤ 1 →
    let V := physicalNativeUVBulkKernel O
      (physicalT2OuterInput Q P i y sites a c (hMarked.trans_lt ENNReal.ofReal_lt_top))
    (V.add (J.smul (-1))).normAt κ.val ρ (u/2) ≤
      ENNReal.ofReal ((4 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2) * (A * d) +
        2 * (c₁/cΓ) * x^2) := by
  intro O u A x J hShell hSmall V
  have hsO : O.shell.dStar = s := (P.chart i y).1
  have hu : u = O.shell.dStar.val := by simp [u, infraredScale]
  have hraw : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) a c ≤
        ENNReal.ofReal d := by
    simpa only [firstBulkSourceMarkedNorm_zero, movingFirstStepBulkKernel_zero_index] using hMarked
  let hp := physicalT2_nativeSeparated O
  let UF := movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
    (movingNativeScale O.shell.dStar) O.shell.p hp (hraw.trans_lt ENNReal.ofReal_lt_top).ne
  let U := UF.toJetKernel
  have hU := (coefficientRgMovingEndpointBoundsAt_of_anchored UF
    (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y)
    (fun _ _ _ => rfl) a c ε O.shell.dStar κ η ρ d
    (hsO.symm ▸ hs) hη (by rwa [hsO]) hc hρ.le hρε hraw).2.1
  have hV := physicalNativeUVOuterInput_norm_le_of_anchored Q P.packingSize (P.packing i)
    sites (P.K i) y O a c hp (hraw.trans_lt ENNReal.ofReal_lt_top).ne ε κ η ρ d Y
    (hsO.symm ▸ hs) hη (by rwa [hsO]) hc hρ.le hρε hd hy hraw
  let V₀ := physicalT2OuterInput Q P i y sites a c (hMarked.trans_lt ENNReal.ofReal_lt_top)
  have he : V₀ = coefficientRgCompensatedInitialInteraction U u y.val := by
    rw [hu]
    rfl
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hx : 0 ≤ x := by dsimp only [x]; positivity [(norm_nonneg _).trans hy]
  change ((physicalNativeUVBulkKernel O V₀).add (J.smul (-1))).normAt _ _ _ ≤ _
  rw [he]
  have hU' : U.normAt κ.val ρ u ≤ ENNReal.ofReal (A*d) := by
    dsimp only [A]
    rw [hu]
    exact hU
  have hV' : (coefficientRgCompensatedInitialInteraction U u y.val).normAt κ.val ρ u ≤
      ENNReal.ofReal x := by
    dsimp only [A,x]
    rw [hu]
    exact hV
  exact physicalPacketFour_correctedRemainder_le_of_outerNorms O U y.val hShell hρ hR
    (mul_nonneg hA hd) hx hSmall hU' hV'

/-- On a ball of size `M*d`, a quadratic branching contribution costs
only a temperature threshold depending on `M`. The coefficient of the
remainder bound therefore precedes the selection of the ball. -/
theorem physicalPacketFour_coldBranch_bound
    {A B c₁ cΓ M d : ℝ} (hd : 0 ≤ d) (h : (A + B * M)^2 * d ≤ 1) (hRatio : 0 ≤ c₁ / cΓ) :
    2 * (c₁ / cΓ) * (A*d + B*(M*d))^2 ≤ 2 * (c₁ / cΓ) * d := by
  calc
    _ = (2 * (c₁/cΓ)) * (((A + B*M)^2 * d) * d) := by ring
    _ ≤ (2 * (c₁/cΓ)) * (1 * d) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hd) (mul_nonneg two_pos.le hRatio)
    _ = _ := by rw [one_mul]

end TiltedIsing.Impl.RG.Packet3
