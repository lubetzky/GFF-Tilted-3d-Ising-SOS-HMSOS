-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedFlow
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # Interface to the sampled two-history estimate on the physical chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Weighted size and two-history difference at a fixed incoming physical scale
(§5.4.2 [`sec:critical-flow`]). The forcing is a parameter so that the same bounds apply
before and after adding the terminal flat reference beta. -/
@[expose] noncomputable def CoefficientRgSampledTwoHistoryBounds
    (B : SourceCriticalHistory → ℕ → JetFlowLocalVector) (s ε ρ δ C : ℝ) : Prop :=
  (∀ H, SourceCriticalHistoryReal H → SourceCriticalHistorySmall H ε ρ →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j‖)) ≤
      ENNReal.ofReal (C * (δ + ε * (ρ + s) + ε ^ 2))) ∧
  ∀ H H', SourceCriticalHistoryReal H → SourceCriticalHistoryReal H' →
    SourceCriticalHistorySmall H ε ρ → SourceCriticalHistorySmall H' ε ρ →
    H.lambda 0 = H'.lambda 0 →
    (⨆ j : ℕ, ENNReal.ofReal (criticalFlowHistoryWeight j * ‖B H j - B H' j‖)) ≤
      ENNReal.ofReal (C * (ε + s + δ / ε)) * sourceCriticalHistoryDistance H H'

/-- The terminal flat contribution in the quartic coordinate of the
sampled forcing (§5.4.2 [`sec:critical-flow`]). -/
@[expose] noncomputable def coefficientRgSampledTerminalFlat
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (j : ℕ) :
    JetFlowLocalVector :=
  (0, 0, (normalizedPureReferenceBeta D (fun _ => H.lambda j) j : ℂ))

/-- The type of the `sourceSampledCausalCriticalTwoHistory_of_S2`,
with the two abbreviations for its bounds and terminal term
spelled out above. The fixed weight and witnessed source precede the
calculus and cutoff ceiling. The fast family precedes the activity
radius and constant, and the chart point comes last (§5.4.2 [`sec:critical-flow`]). -/
@[expose] def CoefficientRgSampledCausalTwoHistoryInput : Prop :=
  ∀ (_hS2 : S2) (w : LiquidHoneycombWeights)
    (P : DressedSourceWitnessedData)
    (_hsource : P.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w)
    (κmax : {u : ℝ // 0 < u}),
    ∃ (K : JetFlowConstants) (εdeg : ConditionalRGDegreeParameter) (S : ℝ),
      0 < S ∧ K.κ ≤ κmax.val ∧ K.ρ ≤ εdeg.val⁻¹ ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler K ∧
      ∀ (F : DressedDispersionSourceFastFamily), F.source = P → F.bStar ≤ 1 → F.s₀.val ≤ S →
        ∀ (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData),
          (∀ y, S2PhysicalChart F y (D y)) →
          ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
            ∀ (y : DressedSourceParameter F.s₀.val F.bStar)
              (W : RenormalizedQuasiparticleInteraction) (hp : W.fermiPoint = (D y).shell.p)
              (δ : ℝ), 0 ≤ δ → δ ≤ K.ε₀ →
              conditionalRGInfraredEndpointNorm εdeg F.s₀ ⟨K.κ, K.κ_pos⟩ W.kernel ≤ ENNReal.ofReal δ →
              let U : JetKernel (D y).shell.p := hp ▸ W.toJetKernel
              let V := coefficientRgCompensatedInitialInteraction U F.s₀.val y.val
              ∀ ε ρ : ℝ, 0 < ε → ε ≤ ε₀ → 0 ≤ ρ →
                let s := infraredScale (criticalHalfCutoff (D y)).shell 0
                let B := fun H j => jetFlowLocalEncode (sourceSampledCausalCriticalBeta (D y) V H j)
                CoefficientRgSampledTwoHistoryBounds (fun H j => B H j - coefficientRgSampledTerminalFlat (D y) H j)
                  s ε ρ δ C ∧
                CoefficientRgSampledTwoHistoryBounds B s ε ρ δ C

/-- Increasing the common bound keeps both inequalities at the same
history radius and physical scale. This comparison is used after the
compact constants have been selected. -/
theorem CoefficientRgSampledTwoHistoryBounds.mono_constant
    {B : SourceCriticalHistory → ℕ → JetFlowLocalVector} {s ε ρ δ C C' : ℝ}
    (h : CoefficientRgSampledTwoHistoryBounds B s ε ρ δ C) (hC : C ≤ C')
    (hs : 0 ≤ s) (hε : 0 < ε) (hρ : 0 ≤ ρ) (hδ : 0 ≤ δ) :
    CoefficientRgSampledTwoHistoryBounds B s ε ρ δ C' := by
  refine ⟨fun H hReal hSmall => (h.1 H hReal hSmall).trans ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (by positivity))
  · intro H H' hReal hReal' hSmall hSmall' hInitial
    refine (h.2 H H' hReal hReal' hSmall hSmall' hInitial).trans ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hε.le hs) (div_nonneg hδ hε.le)))) _

end TiltedIsing.Impl.RG
