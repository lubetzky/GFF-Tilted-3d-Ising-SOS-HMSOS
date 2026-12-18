-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledChartContinuity
public import TiltedIsing.Impl.Transfer.HmsosSampledTuningSeed
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import Mathlib.Tactic

/-! # The signed input to the finite-readout proof on the selected chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The actual Fermi lift at the selected chart has the continuous
coefficients, untrimmed norm and initial trim used in the finite
readout proof. All three statements concern the same signed series at
`S.familyAt` (the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledTuningChartAt.signedSeedInputs_of_anchoredBound
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    {Q : Set OpenDensitySimplex} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledTuningChartAt Q S) {m : ℝ}
    (hMargin : ∀ v : W, let p := liquidRootPlus v.val.toLiquidHoneycombWeights
      m ≤ p.1 ∧ |p.1| ≤ Real.pi - m ∧ |p.2| ≤ Real.pi - m)
    (hSmall : (3 * (S.constants.scale / S.s.val) + 1) * (S.b.val * S.s.val) < m)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching) (a c r : {x : ℝ // 0 < x})
    (εdeg : ConditionalRGDegreeParameter) (C : JetFlowConstants)
    (hC : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hρ : C.ρ ≤ εdeg.val⁻¹) (hDegree : 4 / εdeg.val * Real.sqrt S.s.val ≤ c.val)
    {η δ : ℝ} (hη : 0 < η) (hSpatial : 2 * C.κ * Real.sqrt S.s.val + η ≤ a.val) :
    let X := Q × DressedSourceParameter S.s.val S.b.val
    let K (v : X) := S.familyAt (A.weight v) S.s S.b.val rfl rfl
    let signed (v : X) := movingFirstStepSignedKernel split (K v) L packing 1 S.sites v.2
    ∀ (hp : ∀ v : X, ∀ w w', w ≠ w' → 2 * r.val <
      momentumTorusDistance ((A.cutoff v).shell.p w) ((A.cutoff v).shell.p w'))
      (hAnchor : ∀ v, anchoredKernelNorm (signed v) a c ≠ ⊤),
    let U (v : X) : JetKernel (A.cutoff v).shell.p :=
      (movingFirstStepPhysicalInteraction split L packing (K v) v.2 S.sites a c r
        (A.cutoff v).shell.p (hp v) (hAnchor v)).toJetKernel
    (∀ support, Continuous fun v => signed v support) →
    (∀ v, ENNReal.ofReal (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * (S.s.val ^ 2)⁻¹) *
      anchoredKernelNorm (signed v) a c ≤ ENNReal.ofReal δ) →
    (∀ n l p, Continuous fun v => (U v).value n l p) ∧
    (∀ v, (U v).normAt C.κ C.ρ S.s.val ≤ ENNReal.ofReal δ) ∧
    (∀ v, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U v) (A.cutoff v).shell 0).normAt
      C.κ C.ρ (infraredScale (A.cutoff v).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) := by
  intro X K signed hp hAnchor U hCont hBound
  obtain ⟨hPoints, _, _, _, _⟩ := A.geometry_continuous_of_prescribedPlus
    (A.prescribedPlus_of_bareMargin hMargin hSmall)
  have hs (v : X) : (A.cutoff v).shell.dStar = S.s :=
    (A.physical_chart v).1.trans (S.s_eq (A.weight v))
  have hSeed (v : X) :
      (U v).normAt C.κ C.ρ S.s.val ≤ ENNReal.ofReal δ ∧
      (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U v) (A.cutoff v).shell 0).normAt
        C.κ C.ρ (infraredScale (A.cutoff v).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
    have hDegree' : 4 / εdeg.val * Real.sqrt (A.cutoff v).shell.dStar.val ≤ c.val := by
      rw [hs v]
      exact hDegree
    have hs' : (A.cutoff v).shell.dStar.val ≤ 1 := by rw [hs v]; exact S.s_le_one
    have hSpatial' : 2 * C.κ * Real.sqrt (A.cutoff v).shell.dStar.val + η ≤ a.val := by
      rw [hs v]
      exact hSpatial
    have hBound' : ENNReal.ofReal
        (16 * (1 + 4 / η ^ 2 + 24 / η ^ 4) * ((A.cutoff v).shell.dStar.val ^ 2)⁻¹) *
        anchoredKernelNorm (signed v) a c ≤ ENNReal.ofReal δ := by
      rw [hs v]
      exact hBound v
    obtain ⟨_, hNorm, hTrim⟩ := hmsosI103SampledTuningSeed_of_anchoredBound
      split L packing S.sites (K v) v.2 (A.cutoff v) a c r (hp v) εdeg C hC hρ
      hDegree' hs' hη hSpatial' hBound' (hAnchor v)
    exact ⟨(congrArg Subtype.val (hs v)) ▸ hNorm, hTrim⟩
  refine ⟨fun n l p => ?_, fun v => (hSeed v).1, fun v => (hSeed v).2⟩
  exact coefficientRgMovingFirstStep_jetKernel_continuous_of_signedCoefficients split L packing S.sites
      K Prod.snd a c r (fun v => (A.cutoff v).shell.p) hPoints hp hAnchor hCont n l p

end TiltedIsing.Impl.Transfer
