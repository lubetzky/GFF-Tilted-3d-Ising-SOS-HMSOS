-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceInitialReadout
public import TiltedIsing.Impl.RG.CoefficientRgMovingSliceMarkedNorm

/-! # A shared scale-zero source readout bound on a moving first-step class -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Filter Lozenge
open scoped ENNReal

/-- A fixed moving first-step class has one initial local coefficient
bound for the actual single-edge source. The constant precedes the
temperature, chart parameter, matched dispersion and marked edge
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). This gives the
`initial_readout` field on that class from the free inputs
and its exterior cost margin. -/
theorem coefficientRgPhysicalSourceInitialReadout_uniform_of_movingClass_and_externalInputs
    [LinearOrder FieldOccurrence] {ι : Type*} {Ξ : Type} [TopologicalSpace Ξ]
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (family : TemperatureIndexedFamily Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hsmall : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * 1) * Real.sqrt C.scale ≤
      freeDimerPressure K.weights / 32) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ (family.slice β).betaRange) (ξ : Ξ) (hξ : ξ ∈ (family.slice β).parameterRange),
      ∀ (Q : RGCoefficientSplitCertificate (family.slice β) β hβ ξ hξ) (y : ι)
        (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
        (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
        (e : CoefficientRgEdge),
        ‖coefficientRgPhysicalSourceReadout D O
          (coefficientRgFirstStepSourceField (F := {e}) (movingFirstStepBulkKernel Q K L T sites y)
            D.shell.p) (fun _ => 1) 0‖ ≤ M := by
  let c : {x : ℝ // 0 < x} := ⟨1, zero_lt_one⟩
  obtain ⟨a, ρ, B, hρ, hB, hnorm⟩ :=
    movingFirstStepBulkKernel_markedNorm_slice_of_smallScale_and_externalInputs
      hexistence hparity K family c le_rfl hsmall
  let f := (8 / c.val ^ 2) * (2 / (ρ : ℝ))
  refine ⟨max 1 (f * B.toReal), le_max_left _ _, ?_⟩
  filter_upwards [hnorm] with β hβnorm
  intro hβ ξ hξ Q y L T sites D κ' ρ' O e
  have h := hβnorm hβ ξ hξ Q y L T sites
  have hf : 0 ≤ f := by dsimp [f]; positivity
  exact (coefficientRgPhysicalSourceReadout_zero_of_markedNorm D O _ a c ρ hρ
      (h.trans_lt hB) e).trans ((mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hB.ne h) hf).trans (le_max_right _ _))

end TiltedIsing.Impl.RG
