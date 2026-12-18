-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOutputConstruction
public import TiltedIsing.Impl.RG.CoefficientRgStatementsChildren
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2Chart
import TiltedIsing.Impl.RG.CoefficientRgMatchedInitialTie
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence

/-! # Certify sampled membership at the supplied compensated physical history -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge
open scoped ENNReal

/-- Given the tuned sampled history on the selected moving chart, its
output is a sampled matched member at the supplied scalar record. The
initial interaction is the compensated signed first integration of
the actual slice. The tie holds for every split and enumeration using
the same packing and chart. When the common first-step cap is applied
to this record, the same member can use its exact finite cutoff
(Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem coefficientRgSampledMatchedMember_of_historyInputs_and_compensated
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (MP : CoefficientRgMatchedFlowParameters) (w : LiquidHoneycombWeights)
    (hb : 0 < MP.bStar) (Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (hs : MP.s₀.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt))
    (hbsmall : MP.bStar ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt))
    (C : FirstStepFamilyConstants)
    (K : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) C)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (y : DressedSourceParameter MP.s₀.val MP.bStar) (D : AdaptedInfraredCutoffData)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) MP.a MP.c ≠ ⊤)
    (hc : 1 ≤ MP.c.val)
    (hmargin : firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt C.scale ≤ freeDimerPressure w / 32)
    (hw : K.weights = w)
    (hext : ∀ y' k, K.externalMultiplier y' k =
      firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k)
    (x : SourceCriticalCoordinates)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2) (hr : MP.rDecay = criticalHistoryExponent)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ) :
    let fast := kasteleynMovingFastFamilyOf w Wt MP.s₀ MP.bStar hb hs hbsmall
    C.scale = firstStepFamilyMovingSupportConstant fast.source * MP.s₀.val →
    (∀ y' k, K.covariance.kernel y' k = dressedSourceFastSpatialMatrixElement fast y' k) →
    S2PhysicalChart fast y D →
    let U := (movingFirstStepPhysicalInteraction Q L T K y sites MP.a MP.c MP.r
      D.shell.p hp hK).toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U MP.s₀.val y.val
    let t := (U.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
    let d := coefficientRgMovingScale MP.Cd MP.cd β
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ →
    δ ≤ d → MP.C * d ^ 2 < 1 →
    ‖D.shell.p 0 - liquidRootPlus w‖ + ‖(coefficientRgShellMatchedDispersion D).ell -
      ![ell₀.1, ell₀.2]‖ ≤ MP.C * d →
    CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x →
    ∃ O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧ O.InitialFromCompensated U MP.s₀.val y.val ∧
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r C K := by
  intro fast hsupp hcov hchart U V t d ell₀ hbudget hδd hsmall hgeometry hhistory
  obtain ⟨O, hβO, hwO, hCd, hcd, hεO, hδO, hbudgetO, hbounds, hfree, hcausal, hdisp,
    hlocal, hmatched, hinit⟩ :=
    coefficientRgSampledMatchedOutput_of_historyInputs MP D w V x β t δ hδ hδε hr ε κ hε hκ
      hbudget hδd hsmall hgeometry hhistory
  obtain ⟨hscale, hpoints, hsymbol, hlinear, hmatrix, hprofile⟩ := hchart
  have htie : O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r C K := by
    refine ⟨hb, Wt, hs, hbsmall, L, T, y, hc, hsupp, hmargin, hw, hcov, hext,
      congrArg Subtype.val hscale, hpoints.symm, hsymbol, hlinear, hmatrix, hprofile, hp, ?_⟩
    intro Q' sites'
    have hQ := Q'.eq_of_same_slice Q
    subst Q'
    have he := movingFirstStepSignedKernel_independent Q L T K y 1 sites' sites
    have hK' : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites' y) MP.a MP.c ≠ ⊤ :=
      he.symm ▸ hK
    refine ⟨hK', ?_⟩
    rw [movingFirstStep_initialJetKernel_eq_of_signedKernel_eq Q Q K y L T sites' sites
      MP.a MP.c MP.r D.shell.p hp hK' hK he]
    exact hinit
  exact ⟨O, ⟨hβO, hwO, hCd, hcd, hεO, hδO, hbudgetO, hbounds, hfree,
    hcausal, hdisp, hlocal, hmatched, C, K, htie⟩, hinit, htie⟩

end TiltedIsing.Impl.RG
