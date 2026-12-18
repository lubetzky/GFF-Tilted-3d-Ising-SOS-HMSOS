-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeResponseSelectionAndSourceShell
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
import TiltedIsing.Impl.RG.CriticalFlowNativeResponseSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectorPoint
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import Mathlib.Tactic.NormNum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51
open scoped ENNReal NNReal

local instance selectedSourceShellOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ (ℤ))))

/-- The trial scale and degree caps can reserve the canonical analytic
response on the selected S-8 member. Its positive marked bound gives one
response constant and support-indexed radius before temperature. -/
theorem physicalPacketFive_selectedAnalyticResponse_of_markedRadiusAndSourceShell
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (support floorRate : ℝ) (hSupport : 0 < support) (hRate : 0 < floorRate) :
    ∃ cap degreeMin : ℝ, 0 < cap ∧ 0 < degreeMin ∧
    ∀ (S : S8Selection F W), S.support.val = support →
      S.s.val ≤ cap → degreeMin ≤ S.ε.val⁻¹ →
      floorRate * Real.sqrt S.s.val ≤ S.A.val →
      S8SelectedPositiveMarkedRadius S →
      ∀ C > (0 : ℝ), ∃ Cr > (0 : ℝ), ∃ r : Finset CoefficientRgEdge → ℝ,
        (∀ E, 0 < r E) ∧ ∀ᶠ β : ℝ in atTop,
        ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ (hm : firstBulkSourceMarkedNorm
            (movingFirstStepBulkKernel
              (Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb
                ξ.val (coefficientRgSlopeMemSlice F.range ξ.property β)))
              (S.P.K i) S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤
                ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
            (coordinates : SourceCriticalCoordinates) {Nseed : ℕ} {Buv rate : ℝ},
          S8NativeWindowsAt hb ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top) Nseed Buv rate →
          (∃ U : RGTorusShape, U ∈ (F.D.slice β).tori ∧ Nseed ≤ U.scale) →
          let T : Packet8NativeTrajectoryAt hb ξ.property i.val (coefficientRgMovingScale S.Cd S.cd β) :=
            ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, coordinates⟩
          ∀ {κ ρ : ℝ} (M : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
            M.dBeta ≤ coefficientRgMovingScale S.Cd S.cd β →
            T.history = M.flow.history → T.normalization.Z = M.referenceNormalization →
            M.UniformBounds C criticalHistoryExponent →
            ∃ B : HmsosCanonicalAnalyticBulkResponse, B.C = Cr ∧ B.s₀ = S.s.val / 2 ∧
              (∀ E, (B.sourceFunctional E).radius = r E) ∧
              (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
              (∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) ∧
              T.SourceShellSummabilityByEdgeSet := by
  obtain ⟨cap, degreeMin, hCap, hDegree, hPrepare⟩ :=
    Packet8NativeTrajectoryAt.analyticResponse_of_pressureMemberCapsAndSourceShell support floorRate hSupport hRate
  refine ⟨cap, degreeMin, hCap, hDegree, ?_⟩
  intro S hSupportEq hs hε hSpatial hMarked C hC
  obtain ⟨σ, budget, hσ, hBudget, hMarked⟩ := hMarked
  obtain ⟨Cr, hCr, r, hr, d₀, hd₀, hAt⟩ :=
    hPrepare S.s S.ε hs hε S.A σ budget C S.Y hSpatial hσ hBudget hC S.yNonneg
  refine ⟨Cr, hCr, r, hr, ?_⟩
  have hDecay := firstBulkRate_tendsto_zero S.Cd.val S.cd.val S.cd.property
  filter_upwards [hMarked, hDecay.eventually_le_const hd₀] with β hMark hSmall
  rintro hb ξ i y sites hy hm coordinates Nseed Buv rate hWindows ⟨U, hU, hN⟩
  intro T κ ρ M hd hHistory hZ hFlow
  have hShape : rgTorusShapeNorm U ≤ S.H.val :=
    ((F.D.slice β).bounded_shape U hU).trans ((F.D.shapeConstant_bound β hb).trans S.shape)
  obtain ⟨G, hTwist⟩ := physicalT3_exists_grid_of_twist U (fun _ => 1)
  have hUnit : IsUnitTwist G.twist :=
    hTwist.symm ▸ (show IsUnitTwist (fun _ => 1) from ⟨rfl, norm_one, norm_one⟩)
  obtain ⟨frame, hf, hMember, _⟩ := hWindows hU hN hShape G hUnit
  let p : S8SelectorPoint S Nseed β :=
    S8SelectorPoint.ofComparisonFrame hb ξ i y hy sites hU hN hShape G hUnit frame hf hMember
  obtain ⟨B, hBC, hScale, hRadius, hUV, hShell, _, hSummability⟩ :=
    hAt T M hSupportEq rfl rfl rfl (by norm_num [criticalHistoryExponent])
      (mul_nonneg S.Cd.property.le (Real.exp_pos _).le) hSmall hd hy hHistory hZ hFlow
      (hMark p)
  exact ⟨B, hBC, hScale, hRadius, hUV, hShell, hSummability⟩

end TiltedIsing.Impl.RG.Packet3
