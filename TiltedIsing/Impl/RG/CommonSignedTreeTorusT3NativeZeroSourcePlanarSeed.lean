-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import Mathlib.Tactic

/-! # The cold bound for the corrected planar seed on the supplied member -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped ENNReal Topology

local instance nativeZeroSourcePlanarSeedOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The actual compensated, once-corrected endpoint inherits the cold
temperature rate of the ordinary marked kernel and the matched parameter.
The spatial weight is allowed below the uniform correction bound and is
chosen after the packet's exterior rate. -/
theorem physicalT3_nativePlanarSeed_of_matchedParameter
    (W : CoefficientRgCompactLiquidWeightSet) (support : ℝ) (hSupport : 0 < support) :
    ∃ cap κCap c₁ cΓ : ℝ, 0 < cap ∧ 0 < κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b),
      s.val ≤ cap →
      ∀ (ε : ConditionalRGDegreeParameter) (a : {x : ℝ // 0 < x})
        (κ ρ Cd cd Y : ℝ),
      0 < κ → κ ≤ κCap → 2 * κ * Real.sqrt s.val < a.val →
      0 < ρ → ρ ≤ ε.val⁻¹ →
      (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      0 < Cd → 0 < cd → 0 ≤ Y →
      let c : {x : ℝ // 0 < x} := ⟨16/ε.val, div_pos (by norm_num) ε.property.1⟩
      ∃ Bseed > 0, ∀ᶠ β : ℝ in atTop,
        let δ := coefficientRgMovingScale Cd cd β
        ∀ {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
          {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
          (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
          (i : W.weights) (y : DressedSourceParameter s.val b) (sites : ℕ ≃ HexCoord),
        ‖y.val‖ ≤ Y * δ →
        let w := movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y
        firstBulkSourceMarkedNorm w a c 0 ≤ ENNReal.ofReal δ →
        ∃ hw : firstBulkSourceMarkedNorm w a c 0 < ⊤,
          let O := P.O i y
          let V := physicalNativeUVBulkKernel O (physicalT2OuterInput Q P i y sites a c hw)
          V.normAt κ ρ (infraredScale (movingNativeChart O).shell 0) ≤
            ENNReal.ofReal (Bseed * δ) := by
  obtain ⟨cap, κCap, c₁, cΓ, _, _, _, _, hCap, hκCap, hc₁, hcΓ, _, _, _, _, hPair⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound support hSupport
  refine ⟨min cap 1, κCap, c₁, cΓ, lt_min hCap one_pos, hκCap, hc₁, hcΓ, ?_⟩
  intro s b P hs ε a κ ρ Cd cd Y hκ hκle hSpatial hρ hρε hReserve hCd hcd hY c
  let η := a.val - 2 * κ * Real.sqrt s.val
  have hη : 0 < η := sub_pos.mpr hSpatial
  let B := 16 * (1 + 4 / η^2 + 24 / η^4) * (s.val^2)⁻¹ + (6 * ρ^2 + ρ^4) * Y
  have hB : 0 < B := by
    have hsPos := s.property
    dsimp [B]
    positivity
  let C := 6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg (by norm_num) jetKernelOneStepSelfConstant_nonneg) (sq_nonneg _))
  refine ⟨C * B, mul_pos hC hB, ?_⟩
  have hLimit := firstBulkRate_tendsto_zero Cd cd hcd
  filter_upwards [hLimit.eventually_le_const (div_pos hcΓ (mul_pos hc₁ hB))]
    with β hSmall
  intro δ Ξ inst F hβ ξ hξ Q i y sites hy w hw
  have hδ : 0 < δ := mul_pos hCd (Real.exp_pos _)
  have hwF := hw.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hwF, ?_⟩
  let O := P.O i y
  let V := physicalT2OuterInput Q P i y sites a c hwF
  have hScale : O.shell.dStar.val = s.val := congrArg Subtype.val (P.chart i y).1
  have hRaw : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) a c ≤
      ENNReal.ofReal δ := by
    simpa only [firstBulkSourceMarkedNorm_zero, movingFirstStepBulkKernel_zero_index] using (show firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 ≤
      ENNReal.ofReal δ from hw)
  have hc : 4/ε.val ≤ c.val :=
    div_le_div_of_nonneg_right (by norm_num) ε.property.1.le
  have hMargin : 2 * κ * Real.sqrt O.shell.dStar.val + η ≤ a.val := by
    rw [hScale]
    dsimp [η]
    linarith
  have hOuter := physicalNativeUVOuterInput_norm_le_of_anchored Q P.packingSize (P.packing i)
    sites (P.K i) y O a c (physicalT2_nativeSeparated O)
    (hRaw.trans_lt ENNReal.ofReal_lt_top).ne ε ⟨κ,hκ⟩ η ρ δ (Y * δ)
    (hScale ▸ hs.trans (min_le_right ..)) hη hMargin hc hρ.le hρε hδ.le hy hRaw
  have hV : V.normAt κ ρ (infraredScale O.shell 0) ≤ ENNReal.ofReal (B * δ) := by
    simp only [infraredScale, pow_zero, div_one]
    change (coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
        (movingNativeScale O.shell.dStar) O.shell.p (physicalT2_nativeSeparated O)
        (hRaw.trans_lt ENNReal.ofReal_lt_top).ne).toJetKernel O.shell.dStar.val y.val).normAt
      κ ρ O.shell.dStar.val ≤ _
    refine hOuter.trans_eq ?_
    rw [hScale]
    congr 1
    dsimp [B]
    ring
  obtain ⟨G⟩ := (hPair i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans (min_le_left ..)) y O (P.chart i y)).1.1
  obtain ⟨G'⟩ := coefficientRgReferenceTreeControl_of_smallerWeight G hκ.le hκle
  have hCut : (c₁ / cΓ) * (B * δ) ≤ 1 := by
    change δ ≤ cΓ / (c₁ * B) at hSmall
    have h := (le_div_iff₀ (mul_pos hc₁ hB)).mp hSmall
    rw [div_mul_eq_mul_div, div_le_iff₀ hcΓ]
    convert h using 1 <;> ring
  obtain ⟨hEq, hMass⟩ := physicalNativeUVBulkKernel_roots_of_outerNorm O V G' hρ hReserve
    (mul_nonneg hB.le hδ.le) hV hCut
  change (physicalNativeUVBulkKernel O V).normAt κ ρ
    (infraredScale (movingNativeChart O).shell 0) ≤ ENNReal.ofReal (C * B * δ)
  rw [← hEq, mul_assoc]
  exact (JetKernel.tsum_normAt_le _ _ _ _).trans hMass

end TiltedIsing.Impl.RG.Packet3
