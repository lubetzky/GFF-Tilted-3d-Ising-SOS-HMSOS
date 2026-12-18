-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalSeed
public import TiltedIsing.Impl.Transfer.LastModeF54SampledSeedGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarDensity
import TiltedIsing.Impl.Transfer.LastModeMatchedExactZeroSetup
import Mathlib.Tactic

/-! # The projection from the realized physical sampled member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter

/-- The part of the realized sampled member used by the finite restart.
The chart, history, and compensated signed first step are read at one
member and one `MP`. The scalar is its planar ultraviolet vacuum, fixed
before the finite torus is taken (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeRealizedSampledMemberAt
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {E : DressedDispersionSourceExactZeroFamily} {C₁ : FirstStepFamilyConstants}
    (K : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C₁)
    (MP : CoefficientRgMatchedFlowParameters) (s : ℝ) (sites : ℕ ≃ HexCoord)
    (M : LastModeSampledNormalizationMember E) : Prop :=
  let D := M.chart
  D.shell.dStar.val = s ∧ D.shell.chi = honeycombShellCutoff ∧
  (∀ q, D.A q = physicalDispersionCoordinateMap (E.physicalSetup M.param) q) ∧
  (∀ q, D.shell.chi q = (E.physicalSetup M.param).chi q) ∧
  LastModeSampledTunedHistory M MP β ∧
  ∃ (Q : RGCoefficientSplitCertificate A β hβ ξ hξ) (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching),
  ∃ hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'),
  ∃ hanchor : anchoredKernelNorm
    (movingFirstStepSignedKernel Q K L packing 1 sites M.param) MP.a MP.c ≠ ⊤,
  M.interaction = coefficientRgCompensatedInitialInteraction
    (movingFirstStepPhysicalInteraction Q L packing K M.param sites MP.a MP.c MP.r
      D.shell.p hsep hanchor).toJetKernel s M.param.val ∧
  M.ultravioletScalar = ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K M.param 0 i

/-- Select one physical sampled member at each point with a certified
realization. The same realization at a reference temperature gives a
default outside the temperature tail. -/
theorem lastMode_selectRealizedSampledFamily
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    {W : Set NormalizedLiquidWeight} (E : W → DressedDispersionSourceExactZeroFamily)
    {C₁ : FirstStepFamilyConstants}
    (K : ∀ w, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁)
    (MP : CoefficientRgMatchedFlowParameters) (s : ℝ) (sites : ℕ ≃ HexCoord)
    (β₀ : ℝ) (hβ₀ : β₀ ∈ A.betaRange)
    (hReference : ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : W),
      ∃ M, LastModeRealizedSampledMemberAt hβ₀ hξ (K w) MP s sites M)
    (hRealizedSampledMember : ∀ᶠ β : ℝ in atTop,
      ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : W),
        ∃ M, LastModeRealizedSampledMemberAt hβ hξ (K w) MP s sites M) :
    ∃ member : ∀ (β : ℝ) (_ : β ∈ A.betaRange) (ξ : Ξ) (_ : ξ ∈ A.parameterRange) (w : W),
        LastModeSampledNormalizationMember (E w),
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : W),
        LastModeRealizedSampledMemberAt hβ hξ (K w) MP s sites (member β hβ ξ hξ w) := by
  classical
  let member (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : W) :=
    if h : ∃ M, LastModeRealizedSampledMemberAt hβ hξ (K w) MP s sites M then h.choose
    else (hReference ξ hξ w).choose
  refine ⟨member, ?_⟩
  filter_upwards [hRealizedSampledMember] with β hRealized
  intro hβ ξ hξ w
  dsimp only [member]
  rw [dite_eq_left (hRealized hβ ξ hξ w)]
  exact (hRealized hβ ξ hξ w).choose_spec

set_option backward.isDefEq.respectTransparency false in
/-- The physical chart of the sampled member, with its actual interaction
and history. The side-by-side carrier's producer premise at the same
`MP` and compensated input is

```lean
(hRealizedSampledMember:
 ∃ O: CoefficientRgSampledMatchedBulkFlowOutput D MP.κ MP.ρ,
 O.IsMatchedFlowMember MP F β hβ ξ hξ w ∧
 O.InitialFromCompensated U MP.s₀.val y.val ∧
 O.TiedToMatchedMemberAt F β hβ ξ hξ w MP.s₀ MP.bStar MP.a MP.c MP.r C K)
```

The projection takes `V := O.initialInteraction` and `H := O.flow.history`.
The ultraviolet scalar is the planar vacuum at the same moving endpoint.
The chart equalities are the physical-chart fields on the same parameter
as that endpoint (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
@[expose] noncomputable def lastMode_sampledNormalizationMemberOfPhysicalChart
    (E : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter E.s₀.val E.bStar) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p) (H : SourceCriticalHistory) (Δuv : ℂ)
    (hCenters : D.shell.p = movingFirstStepFermiPoints E.toFast z)
    (hSymbol : ∀ k, D.shell.D k = physicalDressedDispersion (E.physicalSetup z) k)
    (hA : ∀ q, D.A q = physicalDispersionCoordinateMap (E.physicalSetup z) q) :
    LastModeSampledNormalizationMember E where
  param := z
  chart := D
  coordinate_eq := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [hA]
    change physicalDispersionCoordinateMap (E.physicalSetup z) q =
      dressedSourceAdaptedCoordinateMap E.toSmall z q
    simp [dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      DressedDispersionSourceExactZeroFamily.physicalSetup, physicalDispersionCoordinateMap]
  symbol_eq := funext hSymbol
  centers_eq := by
    constructor
    · exact congrFun hCenters 0
    · exact congrFun hCenters 1
  interaction := V
  history := H
  ultravioletScalar := Δuv

/-- Keep the particular compensated input of the certified sampled member.
The resulting projection takes the planar vacuum from the same signed
first step and requires no choice of a representative at finite volume. -/
theorem lastMode_realizedSampledMemberAt_of_compensated
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    {C₁ : FirstStepFamilyConstants} (E : DressedDispersionSourceExactZeroFamily)
    (K : FirstStepFamilyData (DressedSourceParameter E.s₀.val E.bStar) C₁)
    (z : DressedSourceParameter E.s₀.val E.bStar) (sites : ℕ ≃ HexCoord)
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (MP : CoefficientRgMatchedFlowParameters)
    (hCenters : D.shell.p = movingFirstStepFermiPoints E.toFast z)
    (hSymbol : ∀ k, D.shell.D k = physicalDressedDispersion (E.physicalSetup z) k)
    (hA : ∀ q, D.A q = physicalDispersionCoordinateMap (E.physicalSetup z) q)
    (hProfile : D.shell.chi = honeycombShellCutoff)
    (hχ : ∀ q, D.shell.chi q = (E.physicalSetup z).chi q) (hScale : D.shell.dStar.val = MP.s₀.val)
    (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
    (hanchor : anchoredKernelNorm
      (movingFirstStepSignedKernel Q K L packing 1 sites z) MP.a MP.c ≠ ⊤)
    (hV : V = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing K z sites MP.a MP.c MP.r
        D.shell.p hsep hanchor).toJetKernel MP.s₀.val z.val) :
    let Δuv := ∑' i, lastMode_movingPlanarVacuumRootTerm Q L packing K z 0 i
    let M := lastMode_sampledNormalizationMemberOfPhysicalChart E z D V H Δuv hCenters hSymbol hA
    LastModeSampledTunedHistory M MP β →
    LastModeRealizedSampledMemberAt hβ hξ K MP MP.s₀.val sites M := by
  intro Δuv M hTuned
  exact ⟨hScale, hProfile, hA, hχ, hTuned, Q, L, packing, hsep, hanchor, hV, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Recover the initial cutoff from the exact compensated chart and its
scale and profile. In particular the initial signed UV projection and the
sampled shell zero use the same plateau (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_sampledInitialCutoff_of_physicalChart
    (E : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter E.s₀.val E.bStar) (D : AdaptedInfraredCutoffData)
    (hs : D.shell.dStar.val = E.s₀.val)
    (hA : ∀ q, D.A q = physicalDispersionCoordinateMap (E.physicalSetup z) q)
    (hχ : ∀ q, D.shell.chi q = (E.physicalSetup z).chi q) :
    adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff (E.physicalSetup z) := by
  funext q
  unfold adaptedInfraredCutoff physicalDispersionAdaptedCutoff
  rw [show infraredScale D.shell 0 = (E.physicalSetup z).s0.val by
    change infraredScale D.shell 0 = E.s₀.val
    simpa [infraredScale] using hs,
    map_smul, hA, hχ]
  congr 1
  apply Prod.ext <;> simp [div_eq_mul_inv, mul_comm]

/-- Project the causal and uniform bounds of the realized output onto its
own interaction and history. The forward step is definitionally the
successor equation of `coefficientRgSampledIntegratedKernel` in the
sampled carrier. The scalar bound follows from the normalization ratio
at that history (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledTunedHistoryAt_of_causalRatio
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (H : SourceCriticalHistory)
    (MP : CoefficientRgMatchedFlowParameters) (β : ℝ)
    (Z : ℕ → ℝ) (hZpos : ∀ j, 0 < Z j) (quarticLimit : ℝ) :
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    Z = R.Z → SourceCriticalHistoryReal H →
    (letI := jetF54SamplingKernel D
     let output j := ((sourceRGIntegration D g).flowOutput D.shell history V j).localReadout
       (infraredScale Dh.shell (j + 1))
     SourceCriticalForwardStep (fun _ j =>
       ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
         fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
           (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
         (output j).quartic - (P.localCoefficients j).quartic⟩) H) →
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 →
    (∀ j, |Z (j + 1) / Z j - 1| ≤ MP.C * δ ^ 2) →
    (∀ j, criticalFlowQuadraticCoefficientNorm (H.q j) +
      |H.lambda (j + 1) - H.lambda j| + |H.lambda j - quarticLimit| ≤
        MP.C * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j)) →
    |quarticLimit| ≤ MP.C * δ → LastModeSampledTunedHistoryAt D V H MP β := by
  intro δ Dh R ζ P g history hZ hReal hStep hInit hRatio hDecay hLimit
  refine ⟨hStep, hInit, hReal, ?_, quarticLimit, hDecay, hLimit⟩
  intro j
  have hj : 0 < R.Z j := hZ ▸ hZpos j
  have hr : R.Z (j + 1) / R.Z j - 1 = R.z (j + 1) := by
    rw [(R.step j).2, mul_comm, mul_div_cancel_right₀ _ hj.ne', add_sub_cancel_left]
  simpa only [hZ, hr] using hRatio j

/-- Read the normalization ratio on the chart, interaction and history
stored in the realized member. -/
theorem lastMode_sampledTunedHistory_of_causalRatio
    {F : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember F)
    (MP : CoefficientRgMatchedFlowParameters) (β : ℝ)
    (Z : ℕ → ℝ) (hZpos : ∀ j, 0 < Z j) (quarticLimit : ℝ) :
    let D := M.chart
    let V := M.interaction
    let H := M.history
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory H ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    Z = R.Z → SourceCriticalHistoryReal H →
    (letI := jetF54SamplingKernel D
     let output j := ((sourceRGIntegration D g).flowOutput D.shell history V j).localReadout
       (infraredScale Dh.shell (j + 1))
     SourceCriticalForwardStep (fun _ j =>
       ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
         fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
           (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
         (output j).quartic - (P.localCoefficients j).quartic⟩) H) →
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 →
    (∀ j, |Z (j + 1) / Z j - 1| ≤ MP.C * δ ^ 2) →
    (∀ j, criticalFlowQuadraticCoefficientNorm (H.q j) +
      |H.lambda (j + 1) - H.lambda j| + |H.lambda j - quarticLimit| ≤
        MP.C * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j)) →
    |quarticLimit| ≤ MP.C * δ → LastModeSampledTunedHistory M MP β :=
  lastMode_sampledTunedHistoryAt_of_causalRatio M.chart M.interaction M.history MP β Z hZpos quarticLimit

set_option backward.isDefEq.respectTransparency false in
/-- Apply the reality and sampling-radius estimates after substituting
the exact compensated member equality. These are the only additional
geometry inputs to the finite restart (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledSeedGeometry_of_realizedInteraction
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (K : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (E : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter E.s₀.val E.bStar) (D : AdaptedInfraredCutoffData)
    (V : JetKernel D.shell.p)
    (hCenters : D.shell.p = movingFirstStepFermiPoints E.toFast z)
    (hfast : ∀ x, K.covariance.kernel member x = dressedSourceFastSpatialMatrixElement E.toFast z x)
    (hext : ∀ k, K.externalMultiplier member k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (a c r : {x : ℝ // 0 < x})
    (hsep : ∀ ν ν', ν ≠ ν' → 2 * r.val < momentumTorusDistance (D.shell.p ν) (D.shell.p ν'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L packing 1 sites member) a c ≠ ⊤)
    (hV : V = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing K member sites a c r D.shell.p hsep hK).toJetKernel
        E.s₀.val z.val) :
    V.PhysicalReal ∧ ∃ W : RenormalizedQuasiparticleInteraction,
      W.fermiPoint = D.shell.p ∧
      (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ W.radius) ∧
      W.radius ≤ jetEnlargedSamplingRadius D 0 := by
  have hpaired : D.shell.p 1 = -D.shell.p 0 := by
    rw [hCenters]
    exact movingFirstStepFermiPoints_neg E.toFast z
  subst V
  obtain ⟨hReal, W, hW, hBall, hRad⟩ := lastMode_sampledSeedGeometry_of_movingKernels
    D hpaired Q L packing K member sites E.toFast z hfast hext a c r hsep hK
  exact ⟨hReal, W, hW, hBall, hRad.le⟩

end TiltedIsing.Impl.Transfer
