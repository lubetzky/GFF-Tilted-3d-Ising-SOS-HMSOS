-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledBrouwerCertification
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedChartTransport
import Mathlib.Tactic

/-! # The signed first-step member at the fixed-zero matching point -/

public section

namespace TiltedIsing.Impl.Transfer

open Dimers Lozenge RG
open scoped ENNReal

private theorem witnessedSource_of_kasteleynData (B : DressedSourceWitnessedData)
    (w : LiquidHoneycombWeights)
    (h : B.toDressedDispersionSourceData = kasteleynDressedDispersionSourceData w) :
    ∃ Wt, B = kasteleynDressedDispersionSourceWith w Wt := by
  cases B with
  | mk src Wt =>
    change src = kasteleynDressedDispersionSourceData w at h
    subst src
    exact ⟨Wt, rfl⟩

private theorem witnessedFast_eq_of_scales (F G : DressedDispersionSourceFastFamily)
    (hsource : F.source = G.source) (hs : F.s₀ = G.s₀) (hb : F.bStar = G.bStar) : F = G := by
  cases F
  cases G
  cases hsource
  cases hs
  cases hb
  rfl

private theorem selectedReindexedRows
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (v : W)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (hs : S.s = s) (hb : S.b.val = b) :
    let K := S.familyAt v s b hs hb
    K.weights = v.val.toLiquidHoneycombWeights ∧
    (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal
      v.val.toLiquidHoneycombWeights firstParametersProfile.toFun (2 * S.constants.scale) k) ∧
    ∀ (y : DressedSourceParameter s.val b)
      (z : DressedSourceParameter (S.exactZero v).s₀.val (S.exactZero v).bStar),
      y.val = z.val → ∀ x,
        K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement (S.exactZero v).toFast z x := by
  have rows (u : {x : ℝ // 0 < x}) (d : ℝ)
      (hu : (S.exactZero v).s₀ = u) (hd : (S.exactZero v).bStar = d) :
      let K := cast (congrArg₂ (fun (u' : {x : ℝ // 0 < x}) d' =>
        FirstStepFamilyData (DressedSourceParameter u'.val d') S.constants) hu hd) (S.family v)
      K.weights = v.val.toLiquidHoneycombWeights ∧
      (∀ y k, K.externalMultiplier y k = firstStepFamilyPeriodicExternal
        v.val.toLiquidHoneycombWeights firstParametersProfile.toFun (2 * S.constants.scale) k) ∧
      ∀ (y : DressedSourceParameter u.val d) (z : DressedSourceParameter
        (S.exactZero v).s₀.val (S.exactZero v).bStar), y.val = z.val → ∀ x,
        K.covariance.kernel y x = dressedSourceFastSpatialMatrixElement (S.exactZero v).toFast z x := by
    subst u d
    exact ⟨S.weights_eq v, S.exterior_eq v,
      fun y z hy x => (Subtype.ext hy : y = z) ▸ S.covariance_eq v y x⟩
  exact rows s b ((S.s_eq v).trans hs) ((S.b_eq v).trans hb)

set_option backward.isDefEq.respectTransparency false in
/-- The history and endpoint estimates at a chart point certify an actual
sampled member of the signed first step stored in `S`. The signed kernel
is lifted at that point's Fermi momenta and its physical quadratic
compensation uses the point's own parameter (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.40 [`prop:fixed-zero-tuning`]). -/
theorem HmsosI103SampledPhysicalChartAt.member_of_selectedHistory
    [LinearOrder FieldOccurrence]
    {I : Type}
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S)
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (MP : CoefficientRgMatchedFlowParameters)
    (hs : S.s = MP.s₀) (hb : S.b.val = MP.bStar)
    (t : I × DressedSourceParameter S.s.val S.b.val)
    (split : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    (hc : 1 ≤ MP.c.val) (x : SourceCriticalCoordinates)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2) (hr : MP.rDecay = criticalHistoryExponent)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ) :
    let D := A.cutoff t
    let v := A.weight t
    let w := v.val.toLiquidHoneycombWeights
    let E := S.exactZero v
    let K := S.familyAt v MP.s₀ MP.bStar hs hb
    let y : DressedSourceParameter MP.s₀.val MP.bStar :=
      ⟨t.2.val, by rw [← hs, ← hb]; exact t.2.property⟩
    S.constants.scale = firstStepFamilyMovingSupportConstant E.source * E.s₀.val →
    firstStepFamilyExternalCostConstant S.constants (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt S.constants.scale ≤ freeDimerPressure w / 32 →
    ∀ (hp : ∀ ω ω', ω ≠ ω' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel split K L packing 1 S.sites y)
        MP.a MP.c ≠ ⊤),
    let U := (movingFirstStepPhysicalInteraction split L packing K y S.sites MP.a MP.c MP.r
      D.shell.p hp hK).toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U MP.s₀.val t.2.val
    let t₀ := (U.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
    let d := coefficientRgMovingScale MP.Cd MP.cd β
    let ℓ₀ := bareGradientCoordinates (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ →
    δ ≤ d → MP.C * d ^ 2 < 1 →
    ‖D.shell.p 0 - liquidRootPlus w‖ + ‖(coefficientRgShellMatchedDispersion D).ell -
      ![ℓ₀.1, ℓ₀.2]‖ ≤ MP.C * d →
    CoefficientRgSampledMatchedHistoryInputs MP D V t₀ δ d x →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.InitialFromCompensated U S.s.val t.2.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r S.constants K := by
  intro D v w E K y hSupport hMargin hp hK U V t₀ d ℓ₀ hEndpoint hδd hSmall hGeometry hHistory
  have hsE : E.s₀ = MP.s₀ := (S.s_eq v).trans hs
  have hbE : E.bStar = MP.bStar := (S.b_eq v).trans hb
  have hbMP : 0 < MP.bStar := hb ▸ S.b.property
  obtain ⟨Wt, hWt⟩ := witnessedSource_of_kasteleynData E.source w
    (dressedDispersionSourceData_eq_of_chart_eq (S.chart_eq v))
  have hsMP : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt) :=
    hsE ▸ hWt ▸ E.toFast.s₀_small
  have hbSmall : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt) :=
    hbE ▸ hWt ▸ E.toFast.bStar_small
  let G := kasteleynMovingFastFamilyOf w Wt MP.s₀ MP.bStar hbMP hsMP hbSmall
  have hG : G = E.toFast := witnessedFast_eq_of_scales _ _ hWt.symm hsE.symm hbE.symm
  have hPhysical (G' : DressedDispersionSourceFastFamily) (h : G' = E.toFast)
      (y' : DressedSourceParameter G'.s₀.val G'.bStar) (hy : y'.val = (A.parameter t).val) :
      S2PhysicalChart G' y' D := by
    subst G'
    rw [Subtype.ext hy]
    exact A.physical_chart t
  obtain ⟨hWeight, hExterior, hRows⟩ := selectedReindexedRows S v MP.s₀ MP.bStar hs hb
  have hCov (G' : DressedDispersionSourceFastFamily) (h : G' = E.toFast)
      (u : DressedSourceParameter G'.s₀.val G'.bStar)
      (z : DressedSourceParameter MP.s₀.val MP.bStar) (hz : z.val = u.val) (q : HexCoord) :
      K.covariance.kernel z q = dressedSourceFastSpatialMatrixElement G' u q := by
    subst G'
    exact hRows z u hz q
  obtain ⟨O, hO, hInitial, hTie⟩ := coefficientRgSampledMatchedMember_of_historyInputs_and_compensated
    split MP w hbMP Wt hsMP hbSmall S.constants K L packing S.sites y D hp hK hc hMargin
    hWeight hExterior x δ hδ hδε hr ε κ hε hκ
    (by
      change S.constants.scale = firstStepFamilyMovingSupportConstant
        (kasteleynDressedDispersionSourceWith w Wt) * MP.s₀.val
      rw [← hWt, ← hsE]
      exact hSupport)
    (fun z q => hCov G hG z z rfl q)
    (hPhysical G hG y (A.parameter_eq t).symm)
    hEndpoint hδd hSmall hGeometry hHistory
  refine ⟨O, hO, ?_, hTie⟩
  change O.initialInteraction = coefficientRgCompensatedInitialInteraction U S.s.val t.2.val
  exact hInitial.trans (congrArg (fun scale : ℝ =>
    coefficientRgCompensatedInitialInteraction U scale t.2.val) (congrArg Subtype.val hs).symm)

end TiltedIsing.Impl.Transfer
