-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.MovingFirstIntegrationPhysical
public import TiltedIsing.Impl.Transfer.LastModeMovingCommonSampler
import TiltedIsing.Impl.Transfer.LastModeF54SampledEndpointDegree
import TiltedIsing.Impl.RG.CoefficientRgMatchedPhysicalEndpoint
import Mathlib.Tactic

/-! # Uncompensated endpoint budgets used by sampled tuning -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The anchored estimate at the selected first step bounds the actual
signed endpoint before compensation and its trim. Both estimates
apply to the same interaction used by the fixed-zero matching map
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem hmsosI103SampledTuningSeed_of_anchoredBound
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {ι : Type} {Cf : FirstStepFamilyConstants} (K : FirstStepFamilyData ι Cf) (y : ι)
    (D : AdaptedInfraredCutoffData) (a c r : {x : ℝ // 0 < x})
    (hp : ∀ w w', w ≠ w' → 2 * r.val < momentumTorusDistance (D.shell.p w) (D.shell.p w'))
    (ε : ConditionalRGDegreeParameter) (C : JetFlowConstants)
    (hCalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hρ : C.ρ ≤ ε.val⁻¹) (hc : 4 / ε.val * Real.sqrt D.shell.dStar.val ≤ c.val)
    (hs : D.shell.dStar.val ≤ 1) {η δ : ℝ} (hη : 0 < η)
    (hm : 2 * C.κ * Real.sqrt D.shell.dStar.val + η ≤ a.val)
    (hBound : ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (D.shell.dStar.val ^ 2)⁻¹) *
      anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 sites y) a c ≤ ENNReal.ofReal δ)
    (hAnchor : anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 sites y) a c ≠ ⊤) :
    let U := movingFirstStepPhysicalInteraction split L packing K y sites a c r D.shell.p hp hAnchor
    conditionalRGInfraredEndpointNorm ε D.shell.dStar ⟨C.κ, C.κ_pos⟩ U.kernel ≤ ENNReal.ofReal δ ∧
    U.toJetKernel.normAt C.κ C.ρ D.shell.dStar.val ≤ ENNReal.ofReal δ ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ U.toJetKernel D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
  intro U
  let κ : {x : ℝ // 0 < x} := ⟨C.κ, C.κ_pos⟩
  have hEndpoint : conditionalRGInfraredEndpointNorm ε D.shell.dStar κ U.kernel ≤ ENNReal.ofReal δ := by
    rw [movingFirstStepPhysical_endpointNorm_eq_of_reflectedLattice U _ (fun _ _ _ => rfl)]
    exact (lastMode_sampledEndpointNorm_le_of_scaledDegree
      (movingFirstStepSignedKernel split K L packing 1 sites y) D.shell.p ε D.shell.dStar κ η a c
      hs hη hm hc).trans hBound
  have hNorm := (U.toJetKernel.normAt_le_initialMomentNorm C.κ C.ρ D.shell.dStar.val
    D.shell.dStar.property.le).trans ((U.initialMomentNorm_le_endpointNorm ε D.shell.dStar κ C.ρ
      (zero_le_one.trans C.rho_ge_one) hρ).trans hEndpoint)
  have hValid := (lastMode_commonF54SamplingKernel_eq_on_chart D 0).2.2.mpr (jetF54SamplingKernel_valid D 0)
  have hTrim := @JetFlowCalculusBounds.initial_bound lastMode_commonF54SamplingKernel C hCalc
    D.shell hValid ε hρ U
  have hScale : (⟨infraredScale D.shell 0, div_pos D.shell.dStar.property (by positivity)⟩ :
      {s : ℝ // 0 < s}) = D.shell.dStar := Subtype.ext (by simp [infraredScale])
  rw [hScale] at hTrim
  have hConst : 0 ≤ 3 * C.cS := by positivity [C.cS_pos]
  exact ⟨hEndpoint, hNorm, hTrim.trans
    ((mul_le_mul_right hEndpoint _).trans_eq (ENNReal.ofReal_mul hConst).symm)⟩

end TiltedIsing.Impl.Transfer
