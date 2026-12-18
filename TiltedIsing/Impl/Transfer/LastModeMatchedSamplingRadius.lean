-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.RG.JetKernelInitialEmbedding
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # The matched initial interaction on the sampling plateau -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- The physical endpoint built from the signed kernel admits the
enclosing sampling radius at the outer scale. Its kernel value is
independent of the chosen radius (§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_compensatedSeed_samplingRadius
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {ι : Type*}
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (D : AdaptedInfraredCutoffData)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (z : ι) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (a c : {x : ℝ // 0 < x})
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q Kf L T 1 sites z) a c ≠ ⊤) :
    ∃ (R : {x : ℝ // 0 < x})
      (hR : ∀ ω ω', ω ≠ ω' → 2 * R.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω')),
      let W := movingFirstStepPhysicalInteraction Q L T Kf z sites a c R D.shell.p hR hK
      W.radius = jetEnlargedSamplingRadius D 0 ∧
      (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ W.radius) := by
  let R : {x : ℝ // 0 < x} :=
    ⟨jetEnlargedSamplingRadius D 0, (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D 0).1⟩
  have hsep := jetEnlargedSamplingRadius_separated D 0
  have hR (ω ω' : Fin 2) (hne : ω ≠ ω') :
      2 * R.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω') := by
    fin_cases ω <;> fin_cases ω'
    · exact (hne rfl).elim
    · exact hsep
    · change 2 * jetEnlargedSamplingRadius D 0 < momentumTorusDistance (D.shell.p 1) (D.shell.p 0)
      rw [momentumTorusDistance_comm (D.shell.p 1) (D.shell.p 0)]
      exact hsep
    · exact (hne rfl).elim
  refine ⟨R, hR, rfl, ?_⟩
  intro q hq
  have hh := jetShell_norm_le_adaptedMomentumInverse D (⟨q.1, q.2⟩ : ℂ)
  rw [← jetKernelOneStep_momentumNorm] at hh
  exact (hh.trans (mul_le_mul_of_nonneg_left hq (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (by norm_num)
      (div_nonneg D.shell.dStar.property.le (by positivity))))

/-- The actual compensated member can use the enclosing sampling radius
at the outer scale. The radius affects the sampling plateau and the separation
proof, while the planar kernel and its compensation are preserved
(§5.4.1 [`sec:infrared-scales`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.initialFromCompensated_atSamplingRadius_of_sourceTie
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {ι : Type*}
    {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ)
    {Cf : FirstStepFamilyConstants} (Kf : FirstStepFamilyData ι Cf)
    (z : ι) (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q Kf L T 1 sites z) a c ≠ ⊤)
    (s : ℝ) (y : PhysicalChartParameter)
    (htie : O.InitialFromCompensated
      (movingFirstStepPhysicalInteraction Q L T Kf z sites a c r D.shell.p hp hK).toJetKernel s y) :
    ∃ (R : {x : ℝ // 0 < x})
      (hR : ∀ ω ω', ω ≠ ω' → 2 * R.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω')),
      let W := movingFirstStepPhysicalInteraction Q L T Kf z sites a c R D.shell.p hR hK
      W.radius = jetEnlargedSamplingRadius D 0 ∧
      (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ W.radius) ∧
      O.InitialFromCompensated W.toJetKernel s y := by
  obtain ⟨R, hR, hEq, hball⟩ := lastMode_compensatedSeed_samplingRadius Q D Kf z L T sites a c hK
  exact ⟨R, hR, hEq, hball, htie⟩

end TiltedIsing.Impl.Transfer
