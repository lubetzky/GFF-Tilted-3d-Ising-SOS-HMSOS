-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedGeometry
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMemberTie
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchingReadout
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBrouwer
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOutputConstruction
import Mathlib.Tactic

/-! # Certification of the compensated HMSOS member -/

public section

namespace TiltedIsing.Impl.RG

open Dimers Lozenge Filter
open scoped ENNReal ComplexConjugate

/-- The current critical-output field uses its `ρ` as the history
radius. The endpoint budget therefore puts this particular degree
weight below one. A tree estimate can first be proved at its own,
larger degree weight (Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). -/
theorem CoefficientRgMatchedBulkFlowOutput.degreeWeight_lt_one_of_endpointBudget
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (h : O.EndpointBudgetTied) : ρ < 1 := by
  obtain ⟨ε, _, hε, _, _⟩ := h
  exact O.flow.smallness.2.2.2.2.trans_lt (hε ▸ ε.property.2)

/-- A positive degree reserve can be decreased without changing the
signed tree series or its class representative. This transports a tree
bound at degree weight at least one to the smaller radius carried by the
critical-history ball (Theorem 5.17 [`thm:conditional-renormalized-trees`]; §5.4.2 [`sec:critical-flow`]). -/
theorem coefficientRgSourceRepresentation_of_degreeReserve
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (P : JetKernelPrescribedHistory) (V : JetKernel D.shell.p)
    {κ ρ ρ' : ℝ} (hρ : 0 ≤ ρ) (hle : ρ ≤ ρ') (j : ℕ)
    (h : ConditionalRenormalizedTreesSourceRepresentationStatement D g P V κ ρ' j) :
    ConditionalRenormalizedTreesSourceRepresentationStatement D g P V κ ρ j := by
  obtain ⟨⟨K, he, hfinite, hsum⟩, hb, hbeta⟩ := h
  refine ⟨⟨K, he, ?_, hsum⟩, hb, hbeta⟩
  apply lt_of_le_of_lt _ hfinite
  apply ENNReal.tsum_le_tsum
  intro i
  unfold JetKernel.normAt
  apply ENNReal.tsum_le_tsum
  intro n
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hle _)
    (Real.rpow_nonneg (div_nonneg D.shell.dStar.property.le (by positivity)) _)

/-- The remaining analytic clauses at the compensated endpoint selected
by matching. All tests use the corrected causal recursion on the actual
kernel and its outer-chart classes (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
structure CoefficientRgHmsosMatchedHistoryInputs
    (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (t δ d : ℝ) (x : SourceCriticalCoordinates) : Prop where
  real : SourceCriticalHistoryReal (sourceCriticalHistoryOfCoordinates t x)
  forward :
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V)
      (sourceCriticalHistoryOfCoordinates t x)
  initial :
    let Dh := criticalHalfCutoff D
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    V.localReadout (infraredScale Dh.shell 0) =
      (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))).localCoefficients 0
  small : SourceCriticalHistorySmall (sourceCriticalHistoryOfCoordinates t x) MP.ε MP.ρ
  weighted :
    ∃ K > 0, ‖x‖ ≤ K * (δ + infraredScale D.shell 0 * |t| + t ^ 2)
  matchedWeighted :
    (2 + criticalFlowHistoryDecayConstant) * ‖x‖ + |t| ≤ MP.C * d
  scalar :
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    ∃ C > 0, ∀ j, |R.z (j + 1)| ≤
      min (C * (|t| + (δ + infraredScale D.shell 0 * |t| + t ^ 2)) ^ 2) (MP.C * d ^ 2)
  trees :
    let Dh := criticalHalfCutoff D
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let g := criticalCausalShells Dh (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false)
      R.z R.Z false
    let P := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ)))
    ∀ j, ConditionalRenormalizedTreesSourceRepresentationStatement D g P V MP.κ MP.ρ j

/-- A matched quadratic datum with normal tree sums and the uniform
scalar-jet estimate gives a causal output on the physical shell.
The scalar normalization is produced by the very same causal history.
The endpoint budget and the physical kernel are explicit so the
moving-member and marked-source ties can use this output. -/
theorem coefficientRgHmsosMatchedOutput_of_historyInputs
    (MP : CoefficientRgMatchedFlowParameters) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (x : SourceCriticalCoordinates)
    (β t δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ MP.ε ^ 2) (hr : MP.rDecay = criticalHistoryExponent)
    (ε : ConditionalRGDegreeParameter) (κ : {u : ℝ // 0 < u})
    (hε : ε.val = MP.ε) (hκ : κ.val = MP.κ)
    (hbudget : conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ) :
    let d := MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))
    let w := honeycombUnitWeights
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion w)
      (physicalPlaneToComplex (liquidRootPlus w))
    δ ≤ d → MP.C * d ^ 2 < 1 →
    ‖D.shell.p 0 - liquidRootPlus w‖ + ‖(coefficientRgShellMatchedDispersion D).ell -
      ![ell₀.1, ell₀.2]‖ ≤ MP.C * d →
    CoefficientRgHmsosMatchedHistoryInputs MP D V t δ d x →
    ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.beta = β ∧ O.dispersionWeights = w ∧ O.movingConstant = MP.Cd ∧
      O.movingExponent = MP.cd ∧ O.epsilon = MP.ε ∧ O.flow.delta ≤ O.dBeta ∧
      O.EndpointBudgetTied ∧ O.UniformBounds MP.C MP.rDecay ∧
      O.FreeDifferentialIsGradient ∧ O.FlowIsCausal ∧
      O.flow.dispersion = O.dispersion ∧ O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
      O.ShellMatched ∧ O.initialInteraction = V := by
  intro d w ell₀ hδd hsmall hgeometry h
  let input : CoefficientRgSampledMatchedHistoryInputs MP D V t δ d x := { h with }
  obtain ⟨O, hO⟩ := coefficientRgSampledMatchedOutput_of_historyInputs MP D w V x β t δ
    hδ hδε hr ε κ hε hκ hbudget hδd hsmall hgeometry input
  exact ⟨O.toProduction, hO⟩

/-- The scalar record shared by the compensated flow and the marked
estimates. The moving family and its packing witnesses are external
to this record (Lemma 5.27 [`lem:moving-first-integration`]; Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] noncomputable def hmsosEqualWeight_matchedParameters
    (ε : ConditionalRGDegreeParameter) (c a κ r : {u : ℝ // 0 < u})
    (A : HmsosEqualWeightMovingSourceClass c.val) (ρ Cd cd C : ℝ)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hC : 0 < C) : CoefficientRgMatchedFlowParameters :=
  { Cd := Cd
    cd := cd
    C := C
    Cd_pos := hCd
    cd_pos := hcd
    C_pos := hC
    rDecay := criticalHistoryExponent
    rDecay_pos := by norm_num [criticalHistoryExponent]
    s₀ := A.s
    bStar := A.b
    κ := κ.val
    ρ := ρ
    ε := ε.val
    a := a
    c := c
    r := r }

/-- Certify the actual symmetric HMSOS member at a selected compensated
endpoint. The one-edge estimates use that same output, moving family,
coefficient split, and chart point. The hypotheses on the causal history
and its tree expansion are the analytic inputs of this assembly. -/
theorem hmsosEqualWeight_memberAndInitialSource_of_historyInputs
    [LinearOrder FieldOccurrence] (ε : ConditionalRGDegreeParameter)
    (c a κ r : {u : ℝ // 0 < u}) (hc : 1 ≤ c.val)
    (A : HmsosEqualWeightMovingSourceClass c.val) (ρ Cd cd C B : ℝ)
    (hCd : 0 < Cd) (hcd : 0 < cd) (hC : 0 < C) (hρ : 0 < ρ)
    (β : ℝ) (hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange)
    (hξ : (1, 1) ∈ hmsosEqualWeightSlopeSlice.parameterRange)
    (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (y : DressedSourceParameter A.s.val A.b) (D : AdaptedInfraredCutoffData)
    (hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'))
    (hscale : D.shell.dStar = A.s)
    (hpoints : movingFirstStepFermiPoints A.fastFamily y = D.shell.p)
    (hsymbol : ∀ k, D.shell.D k = physicalDressedDispersion (sourceFastSetup A.fastFamily y) k)
    (hlinear : ∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus
      (sourceFastSetup A.fastFamily y) q)
    (hmatrix : ∀ q, D.A q = physicalDispersionCoordinateMap (sourceFastSetup A.fastFamily y) q)
    (hprofile : ∀ q, D.shell.chi q = (sourceFastSetup A.fastFamily y).chi q)
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel (hmsosEqualWeight_unitSplit Q)
      A.data L T 1 sites y) a c ≠ ⊤)
    (x : SourceCriticalCoordinates) (t δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε.val ^ 2) :
    let MP := hmsosEqualWeight_matchedParameters ε c a κ r A ρ Cd cd C hCd hcd hC
    let U := (movingFirstStepPhysicalInteraction (hmsosEqualWeight_unitSplit Q) L T A.data y
      sites a c r D.shell.p hp hK).toJetKernel
    let V := coefficientRgCompensatedInitialInteraction U A.s.val y.val
    let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))
    let ell₀ := bareGradientCoordinates (kasteleynBareDispersion honeycombUnitWeights)
      (physicalPlaneToComplex (liquidRootPlus honeycombUnitWeights))
    δ ≤ d → C * d ^ 2 ≤ 1 / 32 →
    conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff D).shell.dStar κ
      (coefficientRgJetKernelOrdered V) ≤ ENNReal.ofReal δ →
    ‖D.shell.p 0 - liquidRootPlus honeycombUnitWeights‖ +
      ‖(coefficientRgShellMatchedDispersion D).ell - ![ell₀.1, ell₀.2]‖ ≤ C * d →
    CoefficientRgHmsosMatchedHistoryInputs MP D V t δ d x →
    (∀ (O : CoefficientRgMatchedBulkFlowOutput D κ.val ρ),
      O.beta = β → O.movingConstant = Cd → O.movingExponent = cd →
      ∀ E : TorusFirstTreesPlanarSourceEdge, ∃ state free,
        CoefficientRgHmsosInitialSourceBounds O
          (movingFirstStepBulkKernel (hmsosEqualWeight_unitSplit Q) A.data L T sites y)
          (movingFirstStepBareSingleEdge (hmsosEqualWeightFamily.slice β) β () A.data y L T sites E)
          E.toFirstSourceEdge B state free) →
    ∃ O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ,
      O.IsMatchedFlowMember MP hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ honeycombUnitWeights ∧
      O.HasCausalNormalization C ∧
      O.TiedToMatchedMemberAt hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ honeycombUnitWeights
        A.s A.b a c r A.constants A.data ∧
      O.InitialFromCompensated U A.s.val y.val ∧
      ∀ E : TorusFirstTreesPlanarSourceEdge,
        let bare := movingFirstStepBareSingleEdge hmsosEqualWeightSlopeSlice β (1, 1) A.data y L T sites E
        let e := E.toFirstSourceEdge
        let u := -(firstTreePlanarOccurrence (blackVertex e.1)).2
        let K₀ : SourceRGRawKernel := fun n α x =>
          coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel bare D.shell.p) n α (fun i => x i + u)
        let K := sourceRGRawFreeRemainderTrajectory O.prescribedHistory (sourceRGRawMarginalRemainder K₀)
        ∃ (state free₀ : SourceRGRawSourceSpace) (free : ℕ → SourceRGRawSourceSpace),
          CoefficientRgHmsosInitialSourceBounds O (movingFirstStepBulkKernel Q A.data L T sites y)
            bare e B state free₀ ∧
          (∀ j i, free j i =
            (sourceRGRawAnchoredRemainderWeight 0 κ.val ρ (infraredScale D.shell j) i : ℂ) *
              K j (2 * i.1 + 2) i.2.1 i.2.2) ∧
          ‖state - free 0‖ ≤ B * O.dBeta := by
  intro MP U V d ell₀ hδd hsmall hbudget hgeom hhistory hsource
  obtain ⟨O, hβO, hw, hCdO, hcdO, hεO, hδO, hbud, huni, hgrad, hcaus, hdisp, hquad, hshell, hV⟩ :=
    coefficientRgHmsosMatchedOutput_of_historyInputs MP D V x β t δ hδ hδε rfl ε κ rfl rfl
      hbudget hδd (hsmall.trans_lt (by norm_num)) hgeom hhistory
  have hinit : O.InitialFromCompensated U A.s.val y.val := hV
  have htie := hmsosEqualWeight_tiedToMatchedMemberAt_of_compensated Q hc A y D O L T sites a r
    hp hscale hpoints hsymbol hlinear hmatrix hprofile hK hinit
  have hmember : O.IsMatchedFlowMember MP hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ
      honeycombUnitWeights :=
    ⟨hβO, hw, hCdO, hcdO, hεO, hδO, hbud, huni, hgrad, hcaus, hdisp, hquad, hshell,
      A.constants, A.data, htie⟩
  refine ⟨O, hmember, hmember.hasCausalNormalization, htie, hinit, ?_⟩
  intro E
  obtain ⟨state, free, hs⟩ := hsource O hβO hCdO hcdO E
  have hstate := hs.of_unitSplit Q A.data y L T sites E
  have hd : O.dBeta = d := by
    rw [O.dBeta_eq, hCdO, hcdO, hβO]
    rfl
  have hnorm := hmember.hasCausalNormalization
  have hsmall' : C * O.dBeta ^ 2 ≤ 1 / 32 := hd.symm ▸ hsmall
  obtain ⟨_, freePath, hcoords, _, hdefect⟩ :=
    hstate.initialDefect_of_causal hcaus hnorm hsmall' κ.property.le hρ.le
  exact ⟨state, free, freePath, hstate, hcoords, hdefect⟩

/-- The three tuned-chart inputs for Brouwer on the actual signed first
integration. The remainder and the quartic entering the flow both come
from that integration (Lemma 5.28 [`lem:critical-data-moving-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
structure CoefficientRgHmsosTunedChartAt
    {s b : ℝ} (D : DressedSourceParameter s b → AdaptedInfraredCutoffData)
    (U : ∀ y, JetKernel (D y).shell.p)
    (x : DressedSourceParameter s b → SourceCriticalCoordinates) (C d : ℝ) : Prop where
  tuned : ∀ y,
    let H := sourceCriticalHistoryOfCoordinates ((U y).localReadout (s / 2)).quartic.re (x y)
    SourceCriticalHistoryReal H ∧ SourceCriticalForwardStep
      (sourceSampledCausalCriticalBeta (D y) (U y)) H
  continuous : Continuous fun y => criticalHistoryQuadratic (x y) 0
  small : ∀ y, ‖criticalHistoryQuadratic (x y) 0‖ ≤ C * d

/-- The certified initial matching on the actual signed HMSOS chart,
conditional on the tuned coordinates of that chart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] def HmsosEqualWeightCertifiedInitialMatch [LinearOrder FieldOccurrence]
    (ε : ConditionalRGDegreeParameter) (ρ : ℝ) : Prop :=
    let c : {u : ℝ // 0 < u} := ⟨4 / ε.val, div_pos (by norm_num) ε.property.1⟩
    ∃ (A : HmsosEqualWeightMovingSourceClass c.val)
      (D : DressedSourceParameter A.s.val A.b → AdaptedInfraredCutoffData)
      (a κ r : {u : ℝ // 0 < u}) (Cd cd B Cgeo bgeo : ℝ),
    ∃ hp : ∀ y ω ω', ω ≠ ω' →
        2 * r.val < momentumTorusDistance ((D y).shell.p ω) ((D y).shell.p ω'),
      0 < Cd ∧ 0 < cd ∧ 1 ≤ B ∧ 0 < Cgeo ∧ 0 < bgeo ∧
      (∀ y, let P := sourceFastSetup A.fastFamily y
        (D y).shell.dStar = A.s ∧
        movingFirstStepFermiPoints A.fastFamily y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ p, linearDispersion (D y).shell 0 p = physicalDispersionLinearPlus P p) ∧
        (∀ p, (D y).A p = physicalDispersionCoordinateMap P p) ∧
        (∀ p, (D y).shell.chi p = P.chi p)) ∧
      (∀ y, physicalChartParameterNorm y.val ≤ bgeo →
        let w := honeycombUnitWeights
        let ell₀ := bareGradientCoordinates (kasteleynBareDispersion w)
          (physicalPlaneToComplex (liquidRootPlus w))
        ‖(D y).shell.p 0 - liquidRootPlus w‖ +
          ‖(coefficientRgShellMatchedDispersion (D y)).ell - ![ell₀.1, ell₀.2]‖ ≤
            Cgeo * physicalChartParameterNorm y.val) ∧
      ∀ᶠ β : ℝ in atTop,
        ∀ (hβ : β ∈ hmsosEqualWeightSlopeSlice.betaRange)
          (hξ : (1, 1) ∈ hmsosEqualWeightSlopeSlice.parameterRange)
          (Q : RGCoefficientSplitCertificate hmsosEqualWeightSlopeSlice β hβ (1, 1) hξ)
          (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord),
        let q := hmsosEqualWeight_unitSplit Q
        let d := Cd * Real.exp (-cd * Real.rpow β (2 / 5 : ℝ))
        ∃ hK : ∀ y, anchoredKernelNorm (movingFirstStepSignedKernel q A.data L T 1 sites y) a c ≠ ⊤,
          let U (y : DressedSourceParameter A.s.val A.b) :=
            (movingFirstStepPhysicalInteraction q L T A.data y sites a c r
            (D y).shell.p (hp y) (hK y)).toJetKernel
          (∀ M ≥ 0, ∀ y, physicalChartParameterNorm y.val ≤ M * d →
            conditionalRGInfraredEndpointNorm ε (criticalHalfCutoff (D y)).shell.dStar κ
              (coefficientRgJetKernelOrdered
                (coefficientRgCompensatedInitialInteraction (U y) A.s.val y.val)) ≤
              ENNReal.ofReal ((2 + 64 * Real.rpow ε.val (-2 : ℝ) * M) * d)) ∧
          (∀ y (E : TorusFirstTreesPlanarSourceEdge) (O : CoefficientRgMatchedBulkFlowOutput (D y) κ.val ρ),
            O.beta = β → Cd ≤ O.movingConstant → O.movingExponent = cd →
            ∃ state free, CoefficientRgHmsosInitialSourceBounds O
              (movingFirstStepBulkKernel Q A.data L T sites y)
              (movingFirstStepBareSingleEdge hmsosEqualWeightSlopeSlice β (1, 1) A.data y L T sites E)
              E.toFirstSourceEdge B state free) ∧
          ∀ (x : DressedSourceParameter A.s.val A.b → SourceCriticalCoordinates) (C : ℝ),
          CoefficientRgHmsosTunedChartAt D U x C d →
          ∀ M : ℝ, 3 * (C + 1) < M → 0 ≤ M → M * d < A.b * A.s.val →
            ∃ y, physicalChartParameterNorm y.val ≤ M * d ∧
              let H := sourceCriticalHistoryOfCoordinates
                ((U y).localReadout (A.s.val / 2)).quartic.re (x y)
              let V := coefficientRgCompensatedInitialInteraction (U y) A.s.val y.val
              let R := criticalCausalNormalization (criticalCanonicalNormalizationJet (D y) H.lambda)
              SourceCriticalHistoryReal H ∧
              SourceCriticalForwardStep
                (sourceSampledCausalCriticalBeta (D y) V) H ∧
              V.localReadout (A.s.val / 2) =
                (sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))).localCoefficients 0

/-- On the physical symmetric HMSOS slice the external first-integration
inputs supply every term in the Brouwer assembly except the three tuned
history clauses. The matched initial readout and corrected forward step
use the same signed kernel as the first-integration estimates
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem hmsosEqualWeight_initialMatch_of_tunedChart_and_externalInputs
    [LinearOrder FieldOccurrence] (ε : ConditionalRGDegreeParameter)
    {ρ : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε.val⁻¹)
    (hB : BrouwerFixedPointInput) (hexistence : FreeLiquidLawExistenceInput)
    (hparity : HoneycombTorusParitySignInput) :
    HmsosEqualWeightCertifiedInitialMatch ε ρ := by
  unfold HmsosEqualWeightCertifiedInitialMatch
  intro c
  obtain ⟨A, D, a, κ, r, Cd, cd, B, _, hp, hCd, hcd, hBsource, _, hD, hdata⟩ :=
    hmsosEqualWeight_matchingReadouts_of_externalInputs ε hρ.le hρε hexistence hparity
  obtain ⟨Cgeo, bgeo, hCgeo, hbgeo, hgeo⟩ :=
    hmsosEqualWeight_matchedGeometry A D (fun y => (hD y).2.1) (fun y => (hD y).2.2.2.1)
  refine ⟨A, D, a, κ, r, Cd, cd, B, Cgeo, bgeo, hp, hCd, hcd, hBsource, hCgeo, hbgeo, hD, hgeo,
    hdata.mono ?_⟩
  intro β hβdata hβ hξ Q L T sites q d
  obtain ⟨hK, _, hnorm, _, hreal, hbudget, hσ, hgrad, hbound, hsource⟩ := hβdata hβ q L T sites
  refine ⟨hK, ?_⟩
  intro U
  refine ⟨hbudget, ?_, ?_⟩
  · intro y E O hβO hCdO hcdO
    obtain ⟨state, free, hstate⟩ := hsource y E O hβO hCdO hcdO
    exact ⟨state, free, hstate.of_unitSplit Q A.data y L T sites E⟩
  intro x C htuned M hM hMpos hmargin
  have hmatch : CoefficientRgSampledPhysicalMatchingInputs D U x κ.val ρ C d :=
    { scale y := congrArg Subtype.val (hD y).1
      finiteAt y := (hnorm y).trans_lt ENNReal.ofReal_lt_top
      firstReal y := (hreal y).1.localReadout _
      firstContinuous := ⟨hσ, hgrad⟩
      firstSmall y :=
        (le_add_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).trans (hbound y)
      tuned := htuned.tuned
      tunedContinuous := htuned.continuous
      tunedSmall := htuned.small }
  exact coefficientRgSampledPhysicalMatch_of_matchingInputs hB hmatch A.s.property κ.property hρ
    (mul_nonneg hCd.le (Real.exp_pos _).le) hM hMpos hmargin

end TiltedIsing.Impl.RG
