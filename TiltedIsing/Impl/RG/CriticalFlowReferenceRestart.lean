-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDyadic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRestart
import TiltedIsing.Impl.RG.JetKernelTreeLocalZeroTerms
import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # Exact restart at the half cutoff after a zero quartic shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem referenceRestart_trim_zero [JetSamplingKernel]
    (p : Fin 2 → ℝ × ℝ) (S : InfraredShellData) (j : ℕ) :
    (JetKernel.zero p).trim S j = JetKernel.zero p :=
  (JetKernel.zero p).trim_eq_zero_of_onsite_quadratic_zeroJets
    (fun _ _ _ _ => rfl) (fun _ _ _ h => (h rfl).elim) S j

private theorem referenceRestart_integration_zero [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ) :
    (jetKernelCanonicalIntegration g).integration j (JetKernel.zero p) = JetKernel.zero p := by
  apply JetKernel.ext_value
  funext n a x
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) :
      (JetKernel.oneStepCanonicalSelf (g j) d (JetKernel.zero p)).value n a x = 0 :=
    congrArg (fun K : JetKernel p => K.value n a x) (jetKernelTreeCanonicalSelf_zero (g j) d)
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) :
      (JetKernel.oneStepColorContraction (g j) (r + 2) d (fun _ => JetKernel.zero p)).value
        n a x = 0 :=
    JetKernel.oneStepColorContraction_value_zero_of_input_zero (g j) d _ 0 (fun _ _ _ => rfl) n a x
  change (0 : ℂ) + (∑' d, (JetKernel.oneStepCanonicalSelf (g j) d (JetKernel.zero p)).value n a x) +
      (∑' r, ∑' d : JetKernelOneStepColorDatum (r + 2),
        ((r + 2).factorial : ℂ)⁻¹ *
          (JetKernel.oneStepColorContraction (g j) (r + 2) d
            (fun _ => JetKernel.zero p)).value n a x) = 0
  simp only [hSelf, hBranch, mul_zero, tsum_zero, add_zero]

/-- With a zero first quartic and no endpoint remainder, every term of
the first signed reference integration vanishes before trimming. -/
theorem physicalPacketFour_referenceUnrescaled_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (hl : l 0 = 0) :
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true 0 = JetKernel.zero D.shell.p := by
  rw [coefficientRgReferenceUnrescaled_eq_flowInput]
  have hLocal :
      JetKernel.localize D.shell.p (infraredScale D.shell 0) ⟨0, 0, l 0⟩ =
        JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    simp [hl, JetKernel.zero, JetKernel.localize, JetKernel.add, JetKernel.finSum,
      jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite]
  have hTrim := @referenceRestart_trim_zero (jetF54SamplingKernel D) D.shell.p D.shell 0
  have hAdd :
      (JetKernel.zero D.shell.p).add (JetKernel.zero D.shell.p) = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  simp only [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, hLocal, hTrim, hAdd]
  exact referenceRestart_integration_zero _ _

private theorem referenceRestart_trim_halfCutoff (D : AdaptedInfraredCutoffData)
    (K : JetKernel D.shell.p) (j : ℕ) :
    @JetKernel.trim (jetF54SamplingKernel (criticalHalfCutoff D)) _ K
      (criticalHalfCutoff D).shell j =
    @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell (j + 1) := by
  have hKernel (x : ℝ × ℝ) :
      (jetF54SamplingKernel (criticalHalfCutoff D)).kernel (criticalHalfCutoff D).shell j x =
        (jetF54SamplingKernel D).kernel D.shell (j + 1) x := by
    change shellInverseFourierInterpolation (jetCircularSamplingCutoff
      (max 1 ‖jetAdaptedMomentumInverse (criticalHalfCutoff D)‖ *
        (2 * infraredScale (criticalHalfCutoff D).shell j))) x = _
    rw [criticalHalfCutoff_scale]
    rfl
  have hSampling (r : ℕ) (z y : ℤ × ℤ) :
      @jetTaylorSampling (jetF54SamplingKernel (criticalHalfCutoff D))
        (criticalHalfCutoff D).shell j r z y =
      @jetTaylorSampling (jetF54SamplingKernel D) D.shell (j + 1) r z y := by
    simp only [jetTaylorSampling, hKernel]
  have hQuadratic (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
      @JetKernel.quadraticTrimCoefficient (jetF54SamplingKernel (criticalHalfCutoff D)) _ K
        (criticalHalfCutoff D).shell j a y =
      @JetKernel.quadraticTrimCoefficient (jetF54SamplingKernel D) _ K D.shell (j + 1) a y := by
    simp only [JetKernel.quadraticTrimCoefficient, hSampling]
  have hQuartic (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      @JetKernel.quarticTrimCoefficient (jetF54SamplingKernel (criticalHalfCutoff D)) _ K
        (criticalHalfCutoff D).shell j a x =
      @JetKernel.quarticTrimCoefficient (jetF54SamplingKernel D) _ K D.shell (j + 1) a x := by
    simp only [JetKernel.quarticTrimCoefficient, hSampling]
  unfold JetKernel.trim
  congr 2
  funext n a x
  rcases n with _ | _ | _ | _ | n <;>
    simp only [JetKernel.trimRelativeCoefficients, hQuadratic, hQuartic]

/-- If the first quartic is zero, the unrescaled signed reference recursion
after it is exactly the recursion on the half cutoff with shifted
prescribed histories. The sampler is used at the same physical radius
on each aligned shell (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceUnrescaled_restart
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (hl : l 0 = 0) (j : ℕ) :
    criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true (j + 1) =
    criticalComplexCanonicalUnrescaled (criticalHalfCutoff D)
      (criticalComplexPureHistory (fun k => l (k + 1))) (JetKernel.zero (criticalHalfCutoff D).shell.p)
      (fun k => z (k + 1)) true j := by
  let Dh := criticalHalfCutoff D
  let g k := sourceRGShellPairing D (criticalComplexShells D z true k)
  let gh k := sourceRGShellPairing Dh (criticalComplexShells Dh (fun k => z (k + 1)) true k)
  let G := jetKernelCanonicalIntegration g
  let Gh := jetKernelCanonicalIntegration gh
  let Z := JetKernel.zero D.shell.p
  let Zh := JetKernel.zero Dh.shell.p
  let H : JetKernelPrescribedHistory := ⟨fun k => ⟨0, 0, l k⟩, fun k => 1 + z (k + 1)⟩
  let Hh : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨0, 0, l (k + 1)⟩, fun k => 1 + z (k + 1 + 1)⟩
  have hg k : gh k = g (k + 1) := by
    have h := funext (fun w => funext (physicalPacketFour_referenceMultiplier_rebase D z k w))
    change sourceRGShellPairing D _ = _
    rw [h]
  have hintegration (k : ℕ) (K : JetKernel D.shell.p) :
      Gh.integration k K = G.integration (k + 1) K := by
    simp only [Gh, G, JetKernelIntegration.integration, JetKernelIntegration.selfPart,
      JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, hg]
    rfl
  have hInput (k : ℕ)
      (hFlow : @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel Dh) _ Gh Dh.shell Hh Zh k =
        @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell H Z (k + 1)) :
      @JetKernelIntegration.flowInput (jetF54SamplingKernel Dh) _ Gh Dh.shell Hh Zh k =
        @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H Z (k + 1) := by
    have hLoc := congrArg (fun s => JetKernel.localize Dh.shell.p s (Hh.localCoefficients k))
      (criticalHalfCutoff_scale D k)
    exact congrArg₂ JetKernel.add hLoc hFlow
  have hflow (k : ℕ) :
      @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel Dh) _ Gh Dh.shell Hh Zh k =
      @JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell H Z (k + 1) := by
    induction k with
    | zero =>
      have hz : ∀ ζ : ℂ, Z.normalize ζ = Z := by
        intro ζ
        apply JetKernel.ext_value
        funext n a x
        exact mul_zero _
      have hRaw : G.integration 0
          (@JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H Z 0) = Z :=
        (coefficientRgReferenceUnrescaled_eq_flowInput D l z 0).symm.trans
          (physicalPacketFour_referenceUnrescaled_zero D l z hl)
      rw [@JetKernelIntegration.irrelevantFlow_succ (jetF54SamplingKernel D) _ G]
      unfold JetKernelIntegration.flowOutput
      rw [hRaw, hz]
      exact (@referenceRestart_trim_zero (jetF54SamplingKernel Dh) _ _ _).trans
        (@referenceRestart_trim_zero (jetF54SamplingKernel D) _ _ _).symm
    | succ k ih =>
      let K := @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H Z (k + 1)
      let U := @JetKernelIntegration.flowOutput (jetF54SamplingKernel D) _ G D.shell H Z (k + 1)
      have hOut :
          @JetKernelIntegration.flowOutput (jetF54SamplingKernel Dh) _ Gh Dh.shell Hh Zh k = U := by
        exact congrArg (fun L : JetKernel Dh.shell.p => L.normalize (Hh.normalization k))
          ((congrArg (Gh.integration k) (hInput k ih)).trans (hintegration k K))
      have hTrim := congrArg
        (fun L : JetKernel Dh.shell.p => @JetKernel.trim (jetF54SamplingKernel Dh) _ L Dh.shell (k + 1))
        hOut
      exact (@JetKernelIntegration.irrelevantFlow_succ (jetF54SamplingKernel Dh) _ Gh Dh.shell Hh Zh k).trans
        (hTrim.trans
          ((referenceRestart_trim_halfCutoff D U (k + 1)).trans
            (@JetKernelIntegration.irrelevantFlow_succ (jetF54SamplingKernel D) _ G D.shell H Z
              (k + 1)).symm))
  let K := @JetKernelIntegration.flowInput (jetF54SamplingKernel D) _ G D.shell H Z (j + 1)
  have hStep := (congrArg (Gh.integration j) (hInput j (hflow j))).trans (hintegration j K)
  exact (coefficientRgReferenceUnrescaled_eq_flowInput D l z (j + 1)).trans
    (hStep.symm.trans (coefficientRgReferenceUnrescaled_eq_flowInput Dh (fun k => l (k + 1))
      (fun k => z (k + 1)) j).symm)

end TiltedIsing.Impl.RG.Packet3
