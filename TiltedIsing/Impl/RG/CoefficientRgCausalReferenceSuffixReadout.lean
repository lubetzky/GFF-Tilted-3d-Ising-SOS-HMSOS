-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRestart
public import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import Mathlib.Tactic

/-! # Exact reference readouts from the contracted terminal vector

The propagated local quartic is removed and the prescribed scalar is
the unnormalized slope in units of the bare linear jet
(the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- Undo the terminal field normalization on the slope and on the
generated quartic. The propagated quartic contributes exactly the
current prescribed coordinate. The identity is on the actual
sampled reference prefix and its signed contractions. -/
theorem coefficientRgReferenceFlowBeta_readouts_eq_of_finiteAt
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k + 1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let Z := JetKernel.zero D.shell.p
    let s := infraredScale D.shell (j + 1)
    let ζ := H.normalization j
    let V := G.flowInput D.shell H Z j
    let B := G.betaKernel j ζ V
    (G.irrelevantFlow D.shell H Z j).FiniteAt κ ρ (infraredScale D.shell j) →
    B.FiniteAt κ ρ s →
    ‖ζ - 1‖ ≤ 1 / 96 →
    let b := jetFlowLocalEncode (B.localReadout s)
    criticalComplexPrescribedScalar D l z j =
      ζ * b.2.1 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) ∧
    criticalComplexPrescribedQuartic D l z j - l j = ζ ^ 2 * b.2.2 := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro H G Z s ζ V B hI hB hζ b
  let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l) Z z true j
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hs' : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hV : V.FiniteAt κ ρ (infraredScale D.shell j) :=
    (JetKernel.localize_finiteAt _ _ _ _ _).add hI hs.le
  have hV' : (V.normalize ζ).FiniteAt κ ρ s := by
    change (V.normalize ζ).FiniteAt κ ρ (infraredScale D.shell (j + 1))
    rw [infraredScale_succ]
    exact (V.rawCarry_normAt_halve_le hκ.le hρ.le hs ζ hζ).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV)
  have hu : U.normalize ζ = (V.normalize ζ).add B := by
    unfold U
    rw [coefficientRgReferenceUnrescaled_eq_flowInput]
    change (G.integration j V).normalize ζ = _
    apply JetKernel.ext_value
    funext n a x
    simp only [V, B, JetKernelIntegration.integration, JetKernelIntegration.betaKernel,
      JetKernel.add, JetKernel.normalize, mul_add, add_assoc]
  have hlc := G.flowInput_localReadout_of_finiteAt D.shell H Z j κ ρ hκ hρ hI
  have hread : jetFlowLocalEncode ((U.normalize ζ).localReadout s) =
      jetFlowLocalEncode ((V.normalize ζ).localReadout s) + b := by
    rw [hu, hV'.localReadout_add hB hκ hρ hs' s]
    rfl
  rw [JetKernel.localReadout_normalize, JetKernel.localReadout_normalize] at hread
  have hlinear : (V.localReadout s).slope 0 0 = 0 := by
    change (V.localReadout (infraredScale D.shell j)).slope 0 0 = _
    rw [hlc]
    rfl
  have hquartic : (V.localReadout s).quartic = l j := by
    change (V.localReadout (infraredScale D.shell j)).quartic = _
    rw [hlc]
  have hx : ζ ≠ 0 := by
    intro h
    rw [h] at hζ
    norm_num at hζ
  have h1 := congrArg (fun a : JetFlowLocalVector => a.2.1 0 0) hread
  change ζ⁻¹ * (U.localReadout s).slope 0 0 =
    ζ⁻¹ * (V.localReadout s).slope 0 0 + b.2.1 0 0 at h1
  rw [hlinear, mul_zero, zero_add] at h1
  have h2 := congrArg (fun a : JetFlowLocalVector => a.2.2) hread
  change ζ⁻¹ ^ 2 * (U.localReadout s).quartic =
    ζ⁻¹ ^ 2 * (V.localReadout s).quartic + b.2.2 at h2
  rw [hquartic] at h2
  constructor
  · change (U.localReadout s).slope 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) = _
    rw [← h1]
    congr 1
    field_simp
  · change (U.localReadout s).quartic - l j = _
    rw [← sub_eq_iff_eq_add'.mpr h2, ← mul_sub]
    field_simp

end TiltedIsing.Impl.RG
