-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartCorrection
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsRoot
public import TiltedIsing.Impl.RG.CoefficientRgUniformMatchedEndpoint
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # The bulk outer-to-native endpoint contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped ENNReal

/-- The fixed-scale change of low-pass is integrated with the ordinary
untrimmed tree contraction, before the native history begins.
The input is the compensated outer interaction in original units.
§5.4.1 [`sec:infrared-scales`]; Lemma 5.26 [`lem:dressed-dispersion-family`]. -/
@[expose] noncomputable def physicalNativeUVBulkKernel
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p) : JetKernel O.shell.p :=
  (jetKernelCanonicalIntegration
    (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O))).integration 0 V

/-- The same correction preserves the order and allocation of the
physical source slots. The coefficients here have positive external
field degree. The associated bare vacuum is kept separately. -/
@[expose] noncomputable def physicalNativeUVBulkSource
    (O : AdaptedInfraredCutoffData) (U : SourceWord → Raw) : SourceWord → Raw :=
  orderedField (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) U

/-- The ordinary and sourced prescriptions use the same corrected
kernel when the source word is empty. -/
theorem physicalNativeUVBulkSource_nil (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (U : SourceWord → Raw) (hU : U [] = V.value) :
    physicalNativeUVBulkSource O U [] = (physicalNativeUVBulkKernel O V).value := by
  rw [physicalNativeUVBulkSource, orderedField_nil, hU]
  rfl

/-- The ordinary fixed-scale correction sums the actual rooted
terms without localization or field renormalization. The incoming
norm is measured at the outer scale, and the output at the native
scale, half the outer scale. -/
theorem physicalNativeUVBulkKernel_roots_of_outerNorm
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    {κ b c₁ cΓ x : ℝ}
    (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) c₁ cΓ)
    (hb : 0 < b) (hreserve : (2 : ℝ) ^ (-(1/2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (hx : 0 ≤ x) (hV : V.normAt κ b (infraredScale O.shell 0) ≤ ENNReal.ofReal x)
    (hsmall : (c₁ / cΓ) * x ≤ 1) :
    let G := jetKernelCanonicalIntegration (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O))
    let terms := untrimmedRootTerms G 0 (fun _ : Unit => V) 1
    JetKernel.tsum terms = physicalNativeUVBulkKernel O V ∧
      (∑' i, (terms i).normAt κ b (infraredScale (movingNativeChart O).shell 0)) ≤
        ENNReal.ofReal ((6 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b)^2) * x) := by
  intro G terms
  let f := fun _ : Unit => V
  have hF : JetKernel.tsum f = V := by
    apply JetKernel.ext_value
    funext n a y
    simp [f, JetKernel.tsum]
  have hn (K : JetKernel O.shell.p) : K.normalize 1 = K := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hscale : infraredScale (movingNativeChart O).shell 0 = infraredScale O.shell 0 / 2 := by
    simp only [infraredScale, pow_zero, div_one]
    rfl
  have hM : (∑' i, rootNorm (f i) κ b (infraredScale O.shell 0)) ≤ ENNReal.ofReal x := by
    simpa [f, rootNorm] using hV
  obtain ⟨hB, hE⟩ := untrimmedRootTerms_of_shellControl
    (fun _ => sourceRGShellPairing O (movingNativeCorrectionSymbol O)) 0 P hb 1 (by norm_num)
    (by simpa using hreserve) f x hx hM hsmall
  exact ⟨by simpa only [f, hF, hn, physicalNativeUVBulkKernel] using hE,
    by simpa only [terms, G, f, hscale, rootNorm] using hB⟩

/-- The covariance correction can be used in the regular shell image
identities on the outer chart. The primitive estimate is at the
outer scale, with the native output at half that scale. -/
theorem physicalNativeUVCorrection_shellBounds_of_control
    (O : AdaptedInfraredCutoffData) {κ c₁ cΓ : ℝ}
    (P : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ (infraredScale O.shell 0) c₁ cΓ) :
    SourceRGShellBounds O 0 κ c₁ cΓ (movingNativeCorrectionSymbol O) := by
  exact ⟨⟨fun w => (movingNativeCorrection_regular O w).2, ⟨P⟩⟩,
    fun w n => (movingNativeCorrection_regular O w).1.of_le (by simp)⟩

/-- The ordinary input of the cutoff correction can be estimated at
the outer scale directly from the signed endpoint mass. The
degree reserve is paid at that scale. The moving counterterm is measured
at the same outer scale and is added before contraction.
§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]. -/
theorem physicalNativeUVOuterInput_norm_le_of_anchored
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {s b : ℝ} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter s b) C) (z : DressedSourceParameter s b)
    (O : AdaptedInfraredCutoffData) (a c : {x : ℝ // 0 < x})
    (hp : ∀ i j, i ≠ j →
      2 * (movingNativeScale O.shell.dStar).val < momentumTorusDistance (O.shell.p i) (O.shell.p j))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≠ ⊤)
    (ε : ConditionalRGDegreeParameter) (κ : {x : ℝ // 0 < x}) (η ρ d Y : ℝ)
    (hs : O.shell.dStar.val ≤ 1) (hη : 0 < η)
    (hmargin : 2 * κ.val * Real.sqrt O.shell.dStar.val + η ≤ a.val)
    (hc : 4 / ε.val ≤ c.val) (hρ : 0 ≤ ρ) (hρε : ρ ≤ ε.val⁻¹) (hd : 0 ≤ d)
    (hy : ‖z.val‖ ≤ Y)
    (hbudget : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites z) a c ≤
      ENNReal.ofReal d) :
    let s₀ := O.shell.dStar.val
    let W := movingFirstStepPhysicalInteraction Q L T K z sites a c (movingNativeScale O.shell.dStar)
      O.shell.p hp hK
    let V := coefficientRgCompensatedInitialInteraction W.toJetKernel s₀ z.val
    V.normAt κ.val ρ s₀ ≤
      ENNReal.ofReal ((16 * (1 + 4 / η^2 + 24 / η^4) * (s₀^2)⁻¹) * d +
        (6 * ρ^2 + ρ^4) * Y) := by
  intro s₀ W V
  have hW := coefficientRgMovingEndpointBoundsAt_of_anchored W
    (movingFirstStepSignedKernel Q K L T 1 sites z) (fun _ _ _ => rfl)
    a c ε O.shell.dStar κ η ρ d hs hη hmargin hc hρ hρε hbudget
  have hY : 0 ≤ Y := (norm_nonneg _).trans hy
  have hparts : ‖z.val.1‖ ≤ Y ∧ ‖z.val.2.1‖ ≤ Y ∧ ‖z.val.2.2‖ ≤ Y := by
    simpa only [Prod.norm_def, max_le_iff] using hy
  let J := JetKernel.localize O.shell.p s₀ (coefficientRgCompensatingJet z.val)
  have hJ : J.normAt κ.val ρ s₀ ≤ ENNReal.ofReal ((6 * ρ^2 + ρ^4) * Y) := by
    apply JetKernel.localize_normAt_le_of_coefficients_le _ κ.val ρ s₀ O.shell.dStar.property _ Y hY
    · intro w
      fin_cases w <;> simpa [coefficientRgCompensatingJet] using hparts.1
    · intro w i
      fin_cases w <;> fin_cases i
      all_goals first
        | simpa [coefficientRgCompensatingJet] using hparts.2.1
        | simpa [coefficientRgCompensatingJet] using hparts.2.2
    · simpa [coefficientRgCompensatingJet] using hY
  change (W.toJetKernel.add J).normAt κ.val ρ s₀ ≤ _
  refine (JetKernel.add_normAt_le _ _ _ _ _ O.shell.dStar.property.le).trans ?_
  apply (add_le_add hW.2.1 hJ).trans_eq
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]

end TiltedIsing.Impl.RG.Packet3

