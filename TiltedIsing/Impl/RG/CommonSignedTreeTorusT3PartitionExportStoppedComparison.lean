-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonOrdinaryLinear
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportStopped

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge Transfer Weak51
open scoped ENNReal

local instance stoppedP188ComparisonOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Specialize the selected native comparison to the stored matched flow.
The marked finiteness witness from the comparison has the same kernel as
the quantitative marked bound on the run. -/
theorem s8Stopped_nativeComparison_of_selectedFlow_and_windows
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {β : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {ξ : F.K} {i : W.weights}
    {z : DressedSourceParameter S.s.val S.b} {sites : ℕ ≃ HexCoord}
    (hm : firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel
        (Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb ξ.val
          (coefficientRgSlopeMemSlice F.range ξ.property β)))
        (S.P.K i) S.P.packingSize (S.P.packing i) sites z) S.A S.markDegree 0 ≤
      ENNReal.ofReal (coefficientRgMovingScale S.Cd S.cd β))
    (critical : SourceCriticalCoordinates)
    {B Buv rate lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ} {Nseed N₀ : ℕ} :
    let T : Packet8NativeTrajectoryAt hb ξ.property i.val (coefficientRgMovingScale S.Cd S.cd β) :=
      ⟨W, S.support.val, S.s, S.b, S.P, i, rfl, sites, S.A, S.ε, z, hm, critical⟩
    let hw := hm.trans_lt ENNReal.ofReal_lt_top
    T.IsMatched →
    (∃ (κ ρ : ℝ) (flow : CoefficientRgSampledMatchedBulkFlowOutput T.native κ ρ),
      flow.initialInteraction = T.compensated ∧ flow.FlowIsCausal ∧
      flow.UniformBounds B criticalHistoryExponent ∧
      flow.dBeta ≤ coefficientRgMovingScale S.Cd S.cd β) →
    S8NativeWindowsAt hb ξ i z sites hw Nseed Buv rate →
    (∃ hw' : S8MarkedAt hb ξ i z sites,
      S8NativeMatchedAt hb ξ i z sites hw' B criticalHistoryExponent →
      S8NativeWindowsAt hb ξ i z sites hw' Nseed Buv rate →
      S8NativeComparisonAt S hb ξ i z sites hw' lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀) →
    S8NativeComparisonAt S hb ξ i z sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  intro T hw hMatched ⟨κ, ρ, flow, hInput, hCausal, hBounds, hDecay⟩ hWindows ⟨hw', hCompare⟩
  have hPhysical : S8NativeMatchedAt hb ξ i z sites hw B criticalHistoryExponent :=
    ⟨κ, ρ, flow, hCausal, hMatched.endpoint_real, hInput, hBounds, hDecay⟩
  exact hCompare hPhysical hWindows

end TiltedIsing.Impl.RG.Packet3
