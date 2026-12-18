-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportSelectorPoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeMember
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local instance comparisonResponseOnMemberOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- A response produced on receiving points descends to the selected member.
A torus large enough for the native windows provides the frame, and the
response retains the member's ultraviolet value, shell values and limit. -/
theorem s8Stopped_comparisonResponse_of_nativeWindows
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights)
    (y : DressedSourceParameter S.s.val S.b)
    (hy : ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β)
    (sites : ℕ ≃ HexCoord)
    (hm : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel
        (Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hβ ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β)))
        (S.P.K i) S.P.packingSize (S.P.packing i) sites y) S.A S.markDegree 0 ≤
      ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {N : ℕ} {Buv rate : ℝ}
    (hWindow : S8NativeWindowsAt hβ ξ i y sites (hm.trans_lt ENNReal.ofReal_lt_top) N Buv rate)
    (hTorus : ∃ T : RGTorusShape, T ∈ (F.D.slice β).tori ∧ N ≤ T.scale)
    (r : Finset CoefficientRgEdge → ℝ)
    (hResponse : ∀ (p : S8SelectorPoint S N β)
      (hp : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel p.cert (S.P.K p.i)
        S.P.packingSize (S.P.packing p.i) p.sites p.y) S.A S.markDegree 0 ≤
        ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β)),
      p.ξ = ξ → p.i = i → p.y = y → p.sites = sites →
      let T := p.toNativeTrajectory hp critical
      ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
        Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
        Φ.smallerRadius = r E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹) :
    let T : Packet8NativeTrajectoryAt hβ ξ.property i.val (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, y, hm, critical⟩
    ∀ E : Finset CoefficientRgEdge, ∃ Φ : CoefficientRgFiniteSourceFunctional E,
      Φ.ultraviolet = T.uvSource ∧ Φ.scaleTerm = T.shellSource ∧ Φ.limit = T.sourceLimit ∧
      Φ.smallerRadius = r E ∧ Φ.tailConstant = 2 * (1 - coefficientRgSourceRatio)⁻¹ := by
  obtain ⟨L, hL, hN⟩ := hTorus
  have hShape : rgTorusShapeNorm L ≤ S.H.val :=
    ((F.D.slice β).bounded_shape L hL).trans ((F.D.shapeConstant_bound β hβ).trans S.shape)
  obtain ⟨G, hTwist⟩ := physicalT3_exists_grid_of_twist L (fun _ => 1)
  have hUnit : IsUnitTwist G.twist :=
    hTwist.symm ▸ (show IsUnitTwist (fun _ => 1) from ⟨rfl, norm_one, norm_one⟩)
  obtain ⟨frame, hf, hMember, _⟩ := hWindow hL hN hShape G hUnit
  let p : S8SelectorPoint S N β :=
    S8SelectorPoint.ofComparisonFrame hβ ξ i y hy sites hL hN hShape G hUnit frame hf hMember
  exact hResponse p hm rfl rfl rfl rfl

end TiltedIsing.Impl.RG.Packet3
