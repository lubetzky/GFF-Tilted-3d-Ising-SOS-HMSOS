-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta

/-! # Sampled matched flow comparison API -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal ComplexConjugate

/-- The stage-1 matched carrier (Theorem 5.29 [`thm:matched-bulk-flow`]). Its tree field
uses the sampled recursion. The critical-flow carrier, the cutoffs,
the initial interaction and all bounds have their types. -/
structure CoefficientRgSampledMatchedBulkFlowOutput
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) where
  pPlus : ℝ × ℝ
  pMinus : ℝ × ℝ
  dispersionWeights : LiquidHoneycombWeights
  freeFermiPoint : ℝ × ℝ
  freeFermiPoint_eq : freeFermiPoint = liquidRootPlus dispersionWeights
  dressedDifferential : Fin 2 → ℂ
  conjugateDifferential : Fin 2 → ℂ
  dispersion : CoefficientRgMatchedLinearDispersion
  initialInteraction : JetKernel D.shell.p
  epsilon : ℝ
  flow : CoefficientRgCriticalFlowOutput D κ ρ epsilon initialInteraction
  beta : ℝ
  differential_eq : dispersion.ell = dressedDifferential
  flow_dispersion_eq : flow.dispersion = dispersion
  freeDifferential : Fin 2 → ℂ
  movingConstant : ℝ
  movingConstant_pos : 0 < movingConstant
  movingExponent : ℝ
  movingExponent_pos : 0 < movingExponent
  dBeta : ℝ
  dBeta_pos : 0 < dBeta
  dBeta_eq : dBeta = movingConstant *
    Real.exp (-movingExponent * Real.rpow beta (2 / 5 : ℝ))
  pairedFermiPoints : pMinus = (-pPlus.1, -pPlus.2)
  matchingConstant : ℝ
  matchingConstant_pos : 0 < matchingConstant
  matchingBound : ‖pPlus - freeFermiPoint‖ +
      ‖dressedDifferential - freeDifferential‖ ≤ matchingConstant * dBeta
  differentialPairing : ∀ i,
    conjugateDifferential i = -conj (dressedDifferential i)
  flowBound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    criticalFlowQuadraticCoefficientNorm (flow.history.q j) +
      |flow.history.lambda (j + 1) - flow.history.lambda j| +
      |flow.history.lambda j - flow.lambdaLimit| ≤
        C * dBeta * (((2 : ℝ) ^ (-criticalHistoryExponent)) ^ j)
  limitingQuarticBound : ∃ C : ℝ, 0 < C ∧ |flow.lambdaLimit| ≤ C * dBeta
  referenceNormalization : ℕ → ℝ
  referenceNormalization_pos : ∀ j, 0 < referenceNormalization j
  referenceNormalization_eq_flow : referenceNormalization = flow.referenceNormalization
  referenceNormalizationBound : ∃ C : ℝ, 0 < C ∧ ∀ j,
    |referenceNormalization (j + 1) / referenceNormalization j - 1| ≤
      C * dBeta ^ 2
  normalizedShells : SourceRGNormalizedShells
  prescribedHistory : JetKernelPrescribedHistory
  sourceFreeTreeExpansion : ∀ j,
    ConditionalRenormalizedTreesSampledRepresentationStatement D normalizedShells
      prescribedHistory initialInteraction κ ρ j
  actualInitialQuadratic : JetLocalCoefficients
  criticalInitialQuadratic : JetLocalCoefficients
  actualInitialQuadratic_eq : actualInitialQuadratic = criticalInitialQuadratic
  actualInitialQuadratic_flow_eq : actualInitialQuadratic = flow.action.localReadout 0

/-- The matched dispersion linearizes the shell at the plus zero
(Theorem 5.29 [`thm:matched-bulk-flow`]; §5.7.2 [`sec:height-covariance`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.ShellMatched
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) : Prop :=
  D.shell.p 0 = O.pPlus ∧
    ∀ p : EuclideanSpace ℝ (Fin 2),
      (∑ i : Fin 2, O.dispersion.ell i * (p i : ℂ)) =
        linearDispersion D.shell 0 (p 0, p 1)

/-- The initial interaction is the compensated `U + J_y` (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.InitialFromCompensated
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (U : JetKernel D.shell.p) (s₀ : ℝ) (y : PhysicalChartParameter) : Prop :=
  O.initialInteraction = coefficientRgCompensatedInitialInteraction U s₀ y

/-- The same moving first-step family and chart tie at the specified scalar constants
(Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.TiedToMatchedMemberAt
    [LinearOrder FieldOccurrence]
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ F.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
    (s : {x : ℝ // 0 < x}) (b : ℝ) (a c r : {x : ℝ // 0 < x})
    (C : FirstStepFamilyConstants) (K : FirstStepFamilyData (DressedSourceParameter s.val b) C) :
    Prop :=
  ∃ (hb : 0 < b)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceData w))
    (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (hbsmall : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w W))
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    (y : DressedSourceParameter s.val b),
    1 ≤ c.val ∧
    C.scale = firstStepFamilyMovingSupportConstant (kasteleynDressedDispersionSourceWith w W) * s.val ∧
    firstStepFamilyExternalCostConstant C (2 * Real.exp 1 * c.val) * Real.sqrt C.scale ≤
      freeDimerPressure w / 32 ∧
    K.weights = w ∧
    (∀ y' x, K.covariance.kernel y' x = dressedSourceFastSpatialMatrixElement
      (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y' x) ∧
    (∀ y' k, K.externalMultiplier y' k =
      firstStepFamilyPeriodicExternal w firstParametersProfile.toFun (2 * C.scale) k) ∧
    D.shell.dStar.val = s.val ∧
    movingFirstStepFermiPoints (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y = D.shell.p ∧
    (∀ k, D.shell.D k = physicalDressedDispersion
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) k) ∧
    (∀ q, linearDispersion D.shell 0 q = physicalDispersionLinearPlus
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) q) ∧
    (∀ q, D.A q = physicalDispersionCoordinateMap
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y) q) ∧
    (∀ q, D.shell.chi q =
      (sourceFastSetup (kasteleynMovingFastFamilyOf w W s b hb hs hbsmall) y).chi q) ∧
    ∃ hp : ∀ ω ω', ω ≠ ω' → 2 * r.val < momentumTorusDistance (D.shell.p ω) (D.shell.p ω'),
    ∀ (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (sites : ℕ ≃ (ℤ × ℤ)),
      ∃ hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L T 1 sites y) a c ≠ ⊤,
        O.InitialFromCompensated
          (movingFirstStepPhysicalInteraction Q L T K y sites a c r D.shell.p hp hK).toJetKernel
          s.val y.val

/-- The free differential is the gradient of the free dispersion (§5.4.3 [`sec:physical-matching`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.FreeDifferentialIsGradient
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) :
    Prop :=
  ∃ L : (ℝ × ℝ) →L[ℝ] ℂ,
    HasFDerivAt (fun k : ℝ × ℝ =>
        (kasteleynDressedDispersionSource O.dispersionWeights).chart.D.μ
          (physicalPlaneToComplex k)) L O.freeFermiPoint ∧
    ∀ q : ℝ × ℝ, L q = O.freeDifferential 0 * (q.1 : ℂ) + O.freeDifferential 1 * (q.2 : ℂ)

/-- The four matched-flow estimates at fixed constants (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.UniformBounds
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ)
    (C rDecay : ℝ) : Prop :=
  ‖O.pPlus - O.freeFermiPoint‖ + ‖O.dressedDifferential - O.freeDifferential‖ ≤ C * O.dBeta ∧
  (∀ j, criticalFlowQuadraticCoefficientNorm (O.flow.history.q j) +
      |O.flow.history.lambda (j + 1) - O.flow.history.lambda j| +
      |O.flow.history.lambda j - O.flow.lambdaLimit| ≤
        C * O.dBeta * (((2 : ℝ) ^ (-rDecay)) ^ j)) ∧
  |O.flow.lambdaLimit| ≤ C * O.dBeta ∧
  ∀ j, |O.referenceNormalization (j + 1) / O.referenceNormalization j - 1| ≤ C * O.dBeta ^ 2

/-- The half-chart endpoint budget for the actual compensated initial interaction
(Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.EndpointBudgetTied
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) :
    Prop :=
  ∃ (εd : ConditionalRGDegreeParameter) (κd : {x : ℝ // 0 < x}),
    εd.val = O.epsilon ∧ κd.val = κ ∧
    conditionalRGInfraredEndpointNorm εd (criticalHalfCutoff D).shell.dStar κd
      (coefficientRgJetKernelOrdered O.initialInteraction) ≤ ENNReal.ofReal O.flow.delta

/-- The sampled history solves the forward recursion of its compensated
initial interaction with the real-history condition and the same initial jet.
The shell multipliers, normalization, prescribed history and action classes
are those of this history (Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.FlowIsCausal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) : Prop :=
  ∃ (t : ℝ) (x : SourceCriticalCoordinates),
    let Dh := criticalHalfCutoff D
    let full := criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false
    let H := sourceCriticalHistoryOfCoordinates t x
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := sourceCriticalPrescribedHistory H (fun k => 1 + (R.z (k + 1) : ℂ))
    SourceCriticalHistoryReal H ∧
    SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D O.initialInteraction) H ∧
    O.initialInteraction.localReadout (infraredScale Dh.shell 0) = A.localCoefficients 0 ∧
    O.flow.history = H ∧
    O.flow.t = t ∧
    O.referenceNormalization = R.Z ∧
    O.normalizedShells = criticalCausalShells Dh full R.z R.Z false ∧
    O.prescribedHistory = criticalOuterHistory A ∧
    ∀ j, O.flow.action.action j =
      coefficientRgSampledIntegratedAction D O.normalizedShells O.prescribedHistory
        O.initialInteraction j

/-- A sampled matched member at the same scalar `MP`. The moving chart,
endpoint budget and bounds retain their quantifiers (Theorem 5.29 [`thm:matched-bulk-flow`]; §5.5.2 [`sec:finite-volume-sources`]). -/
def CoefficientRgSampledMatchedBulkFlowOutput.IsMatchedFlowMember [LinearOrder FieldOccurrence]
    (MP : CoefficientRgMatchedFlowParameters) {D : AdaptedInfraredCutoffData}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) : Prop :=
  O.beta = β ∧ O.dispersionWeights = w ∧
    O.movingConstant = MP.Cd ∧ O.movingExponent = MP.cd ∧
    O.epsilon = MP.ε ∧ O.flow.delta ≤ O.dBeta ∧ O.EndpointBudgetTied ∧
    O.UniformBounds MP.C MP.rDecay ∧
    O.FreeDifferentialIsGradient ∧
    O.FlowIsCausal ∧
    O.flow.dispersion = O.dispersion ∧
    O.actualInitialQuadratic = O.criticalInitialQuadratic ∧
    O.ShellMatched ∧
    ∃ (Cf : FirstStepFamilyConstants)
      (Kf : FirstStepFamilyData (DressedSourceParameter MP.s₀.val MP.bStar) Cf),
      O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r Cf Kf

/-- The action field reads the actual sampled output in the outer-chart
units. This also holds at scale zero, where the representative is `U + J_y`. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.localReadout_eq_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) (hO : O.FlowIsCausal) (j : ℕ) :
    (O.flow.action.action j).localPart =
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j).localReadout (infraredScale D.shell j) := by
  obtain ⟨t, x, -, -, -, -, -, -, -, -, hAction⟩ := hO
  rw [hAction j]
  rfl

/-- View the migrated carrier in the stage-1 comparison API. Every field
is the corresponding field of the member, including the compensated endpoint,
action history, sampled trees and reference normalization. -/
def CoefficientRgMatchedBulkFlowOutput.toSampled
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κ ρ) :
    CoefficientRgSampledMatchedBulkFlowOutput D κ ρ :=
  { O with }

/-- View a stage-1 sampled output as the migrated production carrier. -/
def CoefficientRgSampledMatchedBulkFlowOutput.toProduction
    {D : AdaptedInfraredCutoffData} {κ ρ : ℝ}
    (O : CoefficientRgSampledMatchedBulkFlowOutput D κ ρ) :
    CoefficientRgMatchedBulkFlowOutput D κ ρ :=
  { O with }

/-- The stage-1 comparison uses exactly the production membership guard
at the caller's parameters. -/
theorem CoefficientRgMatchedBulkFlowOutput.isMatchedFlowMember_toSampled_iff
    [LinearOrder FieldOccurrence] (MP : CoefficientRgMatchedFlowParameters)
    {D : AdaptedInfraredCutoffData} (O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) :
    O.toSampled.IsMatchedFlowMember MP F β hβ ξ hξ w ↔
      O.IsMatchedFlowMember MP F β hβ ξ hξ w :=
  Iff.rfl

/-- Stage-1 witnesses are production members at the same fixed parameters. -/
theorem CoefficientRgSampledMatchedBulkFlowOutput.isMatchedFlowMember_toProduction_iff
    [LinearOrder FieldOccurrence] (MP : CoefficientRgMatchedFlowParameters)
    {D : AdaptedInfraredCutoffData} (O : CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ)
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : ℝ × ℝ)
    (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights) :
    O.toProduction.IsMatchedFlowMember MP F β hβ ξ hξ w ↔
      O.IsMatchedFlowMember MP F β hβ ξ hξ w :=
  Iff.rfl

end TiltedIsing.Impl.RG
