-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedFlowUniform
public import TiltedIsing.Impl.Transfer.LastModeMatchedInitialReality
public import TiltedIsing.Impl.Transfer.LastModeMovingF54MatchedFlow
import TiltedIsing.Impl.Transfer.LastModeMovingBareInputBudget
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkPacking
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CoefficientRgStatementsFirstIntegration

/-! # The selected compensated interaction at the physical outer scale -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers
open scoped ENNReal

/-- The selected bulk member's compensation is the affine jet of its
physical source setup at the outer scale used by the torus chart
(the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.initialInteraction_eq_outerCompensation_of_sourceTie
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (hsetup : M.physical = sourceFastSetup F z)
    (U : JetKernel M.infrared.shell.p)
    (htie : M.bulk.InitialFromCompensated U F.s₀.val z.val) :
    M.bulk.initialInteraction = U.add
      (JetKernel.localize M.infrared.shell.p (infraredScale M.infrared.shell 0)
        (coefficientRgCompensatingJet M.physical.y)) := by
  rw [M.outer_scale_eq, hsetup]
  exact htie

set_option backward.isDefEq.respectTransparency false in
/-- A bound on the selected signed first-step kernel supplies the
initial trim at the physical scale. The quantitative bound may
use its own packing. The affine compensation
contributes to the untrimmed chart, and its trim vanishes exactly
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.f54InitialBudget_of_sourceTie_and_anchoredBound
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (hsetup : M.physical = sourceFastSetup F z)
    {C₁ : FirstStepFamilyConstants}
    (D : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C₁)
    (L₀ L : ℕ+) (packing₀ packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (a c radius : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * radius.val <
      momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
    (q : ℝ) (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L packing 1 sites z)
      a c ≤ ENNReal.ofReal q)
    (C : JetFlowConstants) (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (ε : ConditionalRGDegreeParameter) (η : ℝ) (hη : 0 < η)
    (hρε : C.ρ ≤ ε.val⁻¹) (hreserve : 4 / ε.val ≤ c.val) :
    let s := infraredScale M.infrared.shell 0
    ∀ (hK₀ : anchoredKernelNorm (movingFirstStepSignedKernel Q D L₀ packing₀ 1 sites z) a c ≠ ⊤),
    let W := movingFirstStepPhysicalInteraction Q L₀ packing₀ D z sites a c radius
      M.infrared.shell.p hp hK₀
    s ≤ 1 → 2 * C.κ * Real.sqrt s + η ≤ a.val →
    M.bulk.InitialFromCompensated W.toJetKernel F.s₀.val z.val →
    let K := 16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (s ^ 2)⁻¹
    W.toJetKernel.FiniteAt C.κ C.ρ s ∧ M.bulk.initialInteraction.FiniteAt C.κ C.ρ s ∧
    let trim := @JetKernel.trim lastMode_commonF54SamplingKernel _
      M.bulk.initialInteraction M.infrared.shell 0
    trim.normAt C.κ C.ρ s ≤ ENNReal.ofReal (3 * C.cS * (K * q)) := by
  intro s hK₀ W hs₁ hmargin htie K
  have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
  have hρ : 0 ≤ C.ρ := zero_le_one.trans C.rho_ge_one
  have htied := M.initialInteraction_eq_outerCompensation_of_sourceTie F z hsetup W.toJetKernel htie
  obtain ⟨hW, hV, _⟩ := M.bareInputBudget_of_anchored Q D z sites L₀ packing₀ a c radius hp
    hK₀ ε ⟨C.κ, C.κ_pos⟩ C.ρ η hρ hρε hη hreserve hs₁ hmargin htied
  refine ⟨hW, hV, ?_⟩
  dsimp only
  rw [htied]
  apply lastMode_compensatedInitialTrim_le_of_endpoint C hcalc M.infrared W
    (coefficientRgCompensatingJet M.physical.y) ε (K * q) hρε hW
  have hbound : anchoredKernelNorm (movingFirstStepSignedKernel Q D L₀ packing₀ 1 sites z)
      a c ≤ ENNReal.ofReal q := by
    rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L₀ L packing₀ packing D z 1 sites]
    exact hK
  have hendpoint := initialEndpoint_norm_le (movingFirstStepSignedKernel Q D L₀ packing₀ 1 sites z)
    M.infrared.shell.p ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩ η a c hs₁ hη hmargin hreserve
  have hK₀ : 0 ≤ K := by dsimp only [K]; positivity
  change conditionalRGInfraredEndpointNorm ε ⟨s, hs⟩ ⟨C.κ, C.κ_pos⟩
    (coefficientRgTorusFirstStepOrderedBulkKernel
      (movingFirstStepSignedKernel Q D L₀ packing₀ 1 sites z) M.infrared.shell.p) ≤ _
  rw [coefficientRgTorusFirstStepOrderedBulkKernel_endpointNorm]
  exact hendpoint.trans ((mul_le_mul_right hbound (ENNReal.ofReal K)).trans_eq
    (ENNReal.ofReal_mul hK₀).symm)

end TiltedIsing.Impl.Transfer
