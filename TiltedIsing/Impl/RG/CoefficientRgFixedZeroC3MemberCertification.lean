-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3Production
public import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOutputConstruction
import TiltedIsing.Impl.RG.CoefficientRgMatchedInitialTie
import TiltedIsing.Impl.RG.CoefficientRgMovingPackingIndependence

/-! # Production C3 member certification from the selected causal history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Lozenge
open scoped ENNReal

/-- The initial interaction is tied to every split certificate and every
site enumeration on the selected C3 member. These changes preserve the
signed kernel and therefore preserve the compensated initial interaction. -/
theorem physicalPacketFive_c3Tie_of_initialFromCompensated
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} (MP : CoefficientRgMatchedFlowParameters)
    (P : C3FirstStepMember W support MP.s₀ MP.bStar)
    (i : W.weights) (y : DressedSourceParameter MP.s₀.val MP.bStar) (sites : ℕ ≃ HexCoord)
    (hp : ∀ w w', w ≠ w' →
      2 * MP.r.val < momentumTorusDistance ((P.O i y).shell.p w) ((P.O i y).shell.p w'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites y) MP.a MP.c ≠ ⊤)
    (hc : 1 ≤ MP.c.val)
    (hmargin : firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt P.C.scale ≤ freeDimerPressure i.val / 32)
    (O : CoefficientRgMatchedBulkFlowOutput (P.O i y) MP.κ MP.ρ) :
    let U := (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i)
      y sites MP.a MP.c MP.r (P.O i y).shell.p hp hK).toJetKernel
    O.InitialFromCompensated U MP.s₀.val y.val →
    O.TiedToMatchedMemberAtC3 F β hβ ξ hξ i.val MP.s₀ MP.bStar MP.a MP.c MP.r P.C (P.K i) := by
  intro U hInit
  obtain ⟨hs, hpoints, hsymbol, hlinear, hmatrix, hprofile⟩ := P.chart i y
  have hSource : (P.source i).chart.D = kasteleynBareDispersion i.val ∧
      (P.source i).chart.p = kasteleynFamilyPoint i.val ∧
      (P.source i).chart.chi = Reference.GMT17NativeShell.unitProfile := by
    let S := (P.source i).toDressedDispersionSourceData
    change S.chart.D = _ ∧ S.chart.p = _ ∧ S.chart.chi = _
    have hS : S = kasteleynDressedDispersionSourceDataC3 i.val := P.source_eq i
    rw [hS]
    exact ⟨rfl, rfl, rfl⟩
  have hScale : P.C.scale = firstStepFamilyMovingSupportConstant (P.source i) * MP.s₀.val := by
    rw [P.support_eq, P.scale_eq, P.d_eq]
  refine ⟨P.hb, P.source i, P.hs i, P.hbScale i, P.packingSize, P.packing i, y,
    hSource.1, hSource.2.1, hSource.2.2, hc, hScale, hmargin, P.weight_eq i,
    P.covariance_eq i, P.external_eq i, congrArg Subtype.val hs, hpoints.symm,
    hsymbol, hlinear, hmatrix, hprofile, hp, ?_⟩
  intro Q' sites'
  have hQ := Q'.eq_of_same_slice Q
  subst Q'
  have hEqual := movingFirstStepSignedKernel_independent Q P.packingSize (P.packing i)
    (P.K i) y 1 sites' sites
  have hK' : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites' y) MP.a MP.c ≠ ⊤ := hEqual.symm ▸ hK
  refine ⟨hK', ?_⟩
  rw [movingFirstStep_initialJetKernel_eq_of_signedKernel_eq Q Q (P.K i) y P.packingSize
    (P.packing i) sites' sites MP.a MP.c MP.r (P.O i y).shell.p hp hK' hK hEqual]
  exact hInit

/-- Certify the literal C3 matched-dispersion predicate given the
compensated endpoint budget, geometry bound, and the sampled history
estimates on this selected member. -/
theorem physicalPacketFive_c3Member_of_historyInputs_and_compensated
    [LinearOrder FieldOccurrence]
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ} (MP : CoefficientRgMatchedFlowParameters)
    (P : C3FirstStepMember W support MP.s₀ MP.bStar)
    (i : W.weights) (y : DressedSourceParameter MP.s₀.val MP.bStar) (sites : ℕ ≃ HexCoord)
    (hp : ∀ w w', w ≠ w' →
      2 * MP.r.val < momentumTorusDistance ((P.O i y).shell.p w) ((P.O i y).shell.p w'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q (P.K i) P.packingSize
      (P.packing i) 1 sites y) MP.a MP.c ≠ ⊤)
    (hc : 1 ≤ MP.c.val)
    (hmargin : firstStepFamilyExternalCostConstant P.C (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt P.C.scale ≤ freeDimerPressure i.val / 32)
    (x : SourceCriticalCoordinates)
    (δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2) (hr : MP.rDecay = criticalHistoryExponent)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ) :
    let D := P.O i y
    let U := (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i)
      y sites MP.a MP.c MP.r D.shell.p hp hK).toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U MP.s₀.val y.val
    let t := (U.localReadout (infraredScale (criticalHalfCutoff D).shell 0)).quartic.re
    let d := coefficientRgMovingScale MP.Cd MP.cd β
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion i.val)
      (physicalPlaneToComplex (liquidRootPlus i.val))
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ →
    δ ≤ d → MP.C * d ^ 2 < 1 →
    ‖D.shell.p 0 - liquidRootPlus i.val‖ + ‖(coefficientRgShellMatchedDispersion D).ell -
      ![ell₀.1, ell₀.2]‖ ≤ MP.C * d →
    CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x →
    CoefficientRgPhysicallyMatchedDispersionAtParamsC3 F β hβ ξ hξ MP i.val
      (sourceFastSetup (P.fast i) y) := by
  intro D U V t d ell₀ hBudget hδd hSmall hGeometry hHistory
  obtain ⟨O, hβO, hwO, hCd, hcd, hεO, hδO, hBudgetO, hBounds, hFree, hCausal,
    hDisp, hLocal, hShell, hInit⟩ :=
    coefficientRgSampledMatchedOutput_of_historyInputs MP D i.val V x β t δ hδ hδε hr ε κ hε hκ
      hBudget hδd hSmall hGeometry hHistory
  have hComp : O.toProduction.InitialFromCompensated U MP.s₀.val y.val := hInit
  have hTie := physicalPacketFive_c3Tie_of_initialFromCompensated Q MP P i y sites hp hK hc hmargin
    O.toProduction hComp
  exact ⟨D, O.toProduction, (P.chart i y).2.2.1, inferInstance,
    hβO, hwO, hCd, hcd, hεO, hδO, hBudgetO, hBounds, hFree, hCausal, hDisp, hLocal, hShell,
    P.C, P.K i, hTie⟩

end TiltedIsing.Impl.RG.Packet3
