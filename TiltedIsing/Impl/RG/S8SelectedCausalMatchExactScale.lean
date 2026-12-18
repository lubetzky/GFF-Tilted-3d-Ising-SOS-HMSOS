-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51

/-- The selected causal endpoint carries the exact cold amplitude of the
same compensated history and outer kernel. -/
@[expose] def S8SelectedCausalMatchExactScale
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W) (C : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      let V := s8NativeKernel hβ ξ i y sites hw
      let D := physicalNativeShellChart (movingNativeChart (S.P.O i y))
      ∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ),
        flow.FlowIsCausal ∧ V.PhysicalReal ∧ flow.initialInteraction = V ∧
        flow.UniformBounds C criticalHistoryExponent ∧
        flow.dBeta = coefficientRgMovingScale S.Cd S.cd β

end TiltedIsing.Impl.RG.Packet3
