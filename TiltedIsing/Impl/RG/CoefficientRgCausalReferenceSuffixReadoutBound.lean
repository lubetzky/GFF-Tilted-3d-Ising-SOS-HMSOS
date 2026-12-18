-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceSuffixReadout
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCrossingChart
import TiltedIsing.Impl.RG.CoefficientRgCurvatureRestart
import TiltedIsing.Impl.RG.JetKernelHistoryPolydiscBounds
import Mathlib.Tactic

/-! # The reference slope and quartic on the common prescribed domain

The trajectory estimate supplies the finiteness bounds required to
remove the local carry from the actual signed terminal readouts
(the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- The exact slope and generated-quartic identities on the common
history domain, using the actual terminal signed contractions. -/
theorem coefficientRgReferenceFlowBeta_readouts_eq_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) (e : ℝ)
    (he : 0 ≤ e) (heC : e ≤ C.ε₀) (hl : ∀ h ≤ j, ‖l h‖ ≤ e)
    (hz : ∀ h ≤ j + 1, ‖z h‖ ≤ 1 / 96)
    (hS : ∀ h ≤ j, Nonempty (JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z true h))
      C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k + 1)⟩
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    let Z := JetKernel.zero D.shell.p
    let s := infraredScale D.shell (j + 1)
    let ζ := H.normalization j
    let V := G.flowInput D.shell H Z j
    let b := jetFlowLocalEncode ((G.betaKernel j ζ V).localReadout s)
    criticalComplexPrescribedScalar D l z j =
      ζ * b.2.1 0 0 / linearDispersion D.shell 0 (jetMomentumBasis 0) ∧
    criticalComplexPrescribedQuartic D l z j - l j = ζ ^ 2 * b.2.2 := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro H G Z s ζ V b
  let g h := sourceRGShellPairing D (criticalComplexShells D z true h)
  let I := G.irrelevantFlow D.shell H Z j
  let B := C.C₁ * (C.CLoc * e) ^ 2
  let M := C.CLoc * e + B
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hζ (h : ℕ) (hh : h ≤ j) : ‖H.normalization h - 1‖ ≤ 1 / 96 := by
    simpa only [H, add_sub_cancel_left] using hz (h + 1) (Nat.succ_le_succ hh)
  have hloc (h : ℕ) (hh : h ≤ j) : ((H.localCoefficients h).magnitude : ℝ) ≤ e := by
    simpa [H, JetLocalCoefficients.magnitude, Pi.zero_def, Real.norm_eq_abs] using hl h hh
  have hI : I.normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal B := by
    unfold I
    rw [← coefficientRgReferenceSampler_flow D G H Z j]
    exact @coefficientRgZeroInitialFlow_normAt_le_of_shellControl coefficientRgReferenceSampler _
      C bounds g D.shell H j e he heC (fun h hh => (hS h hh).some)
      (fun h _ => coefficientRgReferenceSampler_valid D (h + 1)) hζ hloc j (Nat.le_succ _)
  have hL : 0 ≤ C.CLoc := by unfold JetFlowConstants.CLoc; positivity
  have hcR := @JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C bounds
  have hB : 0 ≤ B := by
    have hq : jetFlowDecay < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hR : 0 ≤ C.cR := zero_le_one.trans hcR
    unfold B JetFlowConstants.C₁
    positivity [C.c₁_pos, C.cΓ_pos]
  have hx : M ≤ C.inputRadius := by
    simpa only [M, B, mul_zero, add_zero] using
      jetFlowConstants_input_norm_radius C e 0 he heC le_rfl (by positivity [C.cS_pos]) 0
  have hsmall : (C.c₁ / C.cΓ) * M ≤ 1 :=
    (mul_le_mul_of_nonneg_left hx (div_pos C.c₁_pos C.cΓ_pos).le).trans
      (jetFlowConstants_inputRadius_small C hcR).le
  have hV : V.normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal M := by
    change ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add I).normAt
      C.κ C.ρ (infraredScale D.shell j) ≤ _
    rw [show M = C.CLoc * e + B from rfl, ENNReal.ofReal_add (mul_nonneg hL he) hB]
    refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans (add_le_add ?_ hI)
    exact (JetKernel.localize_normAt_le _ _ _ _ hs _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hloc j le_rfl) hL))
  have hfin : (G.betaKernel j ζ V).FiniteAt C.κ C.ρ s := by
    change (G.betaKernel j ζ V).FiniteAt C.κ C.ρ (infraredScale D.shell (j + 1))
    rw [infraredScale_succ]
    exact coefficientRgCurvatureBeta_finiteAt C g j _ hs ζ (hζ j le_rfl) V
      (add_nonneg (mul_nonneg hL he) hB) (hS j le_rfl).some hV hsmall
  exact coefficientRgReferenceFlowBeta_readouts_eq_of_finiteAt D l z j C.κ_pos hρ
    (hI.trans_lt ENNReal.ofReal_lt_top) hfin (hζ j le_rfl)

end TiltedIsing.Impl.RG
