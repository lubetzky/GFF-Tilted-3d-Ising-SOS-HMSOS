-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingDiagUVReadout
public import TiltedIsing.Impl.RG.WitnessMovingDiagUVScalarLeaf
public import TiltedIsing.Impl.RG.WitnessMovingProducerSeedDiag
import Mathlib.Tactic

/-! # The diagonal ultraviolet leaves and the signed seed on the diagonal slices

`Packet6SampledUVReadoutAllE` is `Packet6SampledUVReadoutAll` (`WitnessMovingProducerSeedDiag.lean`)
with an exposed body; `packet6SampledUVReadoutAllE` proves it from the diagonal port
`lastMode_sampledUltravioletReadout_with_spatialReserve_diag`. `packet6MovingMarkedSeedOn_of_uvLeavesM` is
`packet6MovingMarkedSeedOn_of_uvLeaves` with the marked family `m` for the scalar leaf
(`Packet6SampledUVScalarOnM`); `packet6MovingMarkedSeedOn_of_diagonalLeaves` discharges both leaves. -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

/-- The statement of `lastMode_sampledUltravioletReadout_with_spatialReserve` on the diagonal slices (exposed copy of `Packet6SampledUVReadoutAll`). -/
@[expose] def Packet6SampledUVReadoutAllE
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (activity : {x : ℝ // 0 < x}) : Prop :=
  ∀
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : activity.val * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : activity.val * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * activity.val) *
      Real.sqrt C₁.scale ≤ p / 32),

    ∃ (aTrim : {x : ℝ // 0 < x}) (rate : ℝ) (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < rate ∧
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
      LastModeSampledUVSpatialReserves C₁ p extRate rowRadius cD aB sE ∧
      aTrim.val = lastMode_planarSpatialReserve p C₁ ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (Cflow Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cflow →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = Cflow.κ →
      ∀ (ε : ConditionalRGDegreeParameter), Cflow.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ sMin sMax ηTrim : ℝ, 0 < sMin → sMax ≤ 1 → 0 < ηTrim → MP.cd < rate →
      4 / ε.val * Real.sqrt sMax ≤ MP.c.val →
      2 * Cflow.κ * Real.sqrt sMax + ηTrim ≤ aTrim.val →
      ∀ (uvRate amplitude Cuv : ℝ),
        0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
        (MP.cd ≤ min bB (min c b) ∨
          2 * uvRate ≤ min (min cB a / Real.sqrt (6 * F.shapeConstant * sMax))
            ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt sMax)) →
        uvRate ≤ min (min cB a / Real.sqrt (6 * F.shapeConstant * sMax))
          ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt sMax) →
        (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * MP.Cd →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
    ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    let out := torusFirstStepImageSiteEquiv T
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y MP.c.val out →
    ∀ {E : DressedDispersionSourceExactZeroFamily}
      (M : LastModeSampledNormalizationMember E),
    let P := M.chart
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    s = setup.s0.val → sMin ≤ s → s ≤ sMax →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) MP.a MP.c ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      MP.a MP.c MP.r p₀ hsep hK).toJetKernel
    M.interaction = coefficientRgCompensatedInitialInteraction bulk s setup.y →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    2 * Cflow.ρ * Real.sqrt s ≤ MP.c.val →
    (Cflow.κ / 2) * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ‖grassmannScalarPart (torusFirstStepSiteCount T) (∑' j, log j) -
      (rgTorusVolume T : ℂ) * M.ultravioletScalar‖ ≤ Cuv * δ →
    LastModeSampledUltravioletReadout hT β ξ S cut M MP Cflow Cvac uvRate amplitude Cuv

theorem packet6SampledUVReadoutAllE
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight) (activity : {x : ℝ // 0 < x}) :
    Packet6SampledUVReadoutAllE F hexistence hparity K activity := by
  unfold Packet6SampledUVReadoutAllE
  intro family cutOf C₁ hcut p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hRegularCost hPlanarCost
  exact lastMode_sampledUltravioletReadout_with_spatialReserve_diag F hHpos hexistence hparity K
    family cutOf C₁ activity hcut p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hRegularCost hPlanarCost

set_option backward.isDefEq.respectTransparency false in
/-- Conditional assembly (`_of_`): `packet6MovingMarkedSeedOn_of_uvLeaves` with the marked family `m` for the scalar leaf. -/
theorem packet6MovingMarkedSeedOn_of_uvLeavesM
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (m : CoefficientRgMarkedEnvelopeFamily F)
    (hLeafC : Packet6SampledUVScalarOnM.{0} F m hexistence hparity K hK activity)
    (hLeafE : Packet6SampledUVReadoutAllE.{0} F hexistence hparity K activity) :
    ∃ dCommon p extRate : ℝ, 0 < dCommon ∧ 0 < p ∧ 0 < extRate ∧
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (_hscale : ∀ w, (E w).s₀.val = s.val)
    (_hchart : ∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (_hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (_hExtExponent : C₁.externalExponent ≤ extExponent) (_hExtMass : C₁.externalMass ≤ extBound)
    (Cfast rowRadius rowMass : ℝ) (_hCfast : 0 < Cfast) (_hrowRadius : 0 < rowRadius)
    (_hrowMass : 0 < rowMass)
    (_hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (E w).toFast z) k‖ ≤ Cfast)
    (_hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (_hCommon : C₁.scale ≤ dCommon)
    (_hSupport : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale),
    ∃ (trimRate κCap : ℝ),
      0 < trimRate ∧ 0 < κCap ∧
    (∀ κ, LastModeSampledSpatialBudget C₁ p extRate rowRadius s.val κ → κ ≤ κCap) ∧
    (∀ (B : LastModeSampledFrameCalculus F.shapeConstant), B.flow.κ ≤ κCap →
    ∀ (MP : CoefficientRgMatchedFlowParameters), MP.c = activity →
    ∀ (ε : ConditionalRGDegreeParameter), B.vacuum.ρ ≤ ε.val⁻¹ →
    4 / ε.val * Real.sqrt s.val ≤ MP.c.val →
    s.val ≤ 1 → MP.cd < trimRate →
    ∀ (KF : ∀ w : K, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁),
    (∀ w, (KF w).weights = w.val.toLiquidHoneycombWeights) →
    (∀ w z x, (KF w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
    (∀ w z k, (KF w).externalMultiplier z k =
      firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
        (2 * C₁.scale) k) →
    ∃ uvRate amplitude : ℝ, 0 < uvRate ∧ 0 ≤ amplitude ∧
      Packet6MovingMarkedSeedOn F.slice F.shapeConstant K E s cutOf B MP uvRate amplitude 1
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M)) := by
  obtain ⟨dFirst, hdFirst, scalar⟩ := hLeafC
  obtain ⟨p, dOuter, extMass, extRate, hp, hdOuter, hExtMass, hExtRate, hexterior, hpress, margins⟩ :=
    packet6_commonOuterMargins K hK activity.val extExponent extBound activity.property hExtBound
  refine ⟨min dFirst dOuter, p, extRate, lt_min hdFirst hdOuter, hp, hExtRate, ?_⟩
  intro E s hscale hchart cutOf C₁ hcut hExponent hMass
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hCommon hSupport
  have hFirst := hCommon.trans (min_le_left dFirst dOuter)
  obtain ⟨_, hRegularCost, hPlanarCost, hmargin⟩ :=
    margins C₁ hExponent hMass (hCommon.trans (min_le_right dFirst dOuter))
  obtain ⟨hPlateau, Bsc, bSc, hBsc, hbSc, scalar⟩ :=
    scalar E s.val s.property (fun w => (hscale w).ge) hchart C₁ hFirst hSupport cutOf hcut
  obtain ⟨aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, hTrimRate,
    ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE, hUVSpatial, hTrimSpatial, seed⟩ :=
    hLeafE (fun w => (E w).toFast) cutOf C₁ hcut p extMass extRate hp hExtMass hExtRate hpress
      hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites
      hRegularCost hPlanarCost
  let u := Real.sqrt s.val
  let reserve := min (min cD (sE / 2)) aB
  let κCap := min (aTrim.val / (4 * u)) (2 * reserve / u)
  have hu : 0 < u := Real.sqrt_pos.2 s.property
  have hReserve : 0 < reserve := lt_min (lt_min hcD (half_pos hsE)) haB
  have hκCap : 0 < κCap :=
    lt_min (div_pos aTrim.property (mul_pos (by norm_num) hu))
      (div_pos (mul_pos (by norm_num) hReserve) hu)
  refine ⟨trimRate, κCap, hTrimRate, hκCap,
    fun κ h => hUVSpatial.spatialCap_le hTrimSpatial s.property h, ?_⟩
  intro B hκCap'
  let C := B.flow
  let Cvac := B.vacuum
  have hκv : Cvac.κ = C.κ := B.spatial_eq
  have hρv : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ := B.degree_le
  have hTrimMargin : 2 * C.κ * u < aTrim.val := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hu)).mp
      (hκCap'.trans (min_le_left _ _))
    linarith only [h, aTrim.property]
  have hκReserve : C.κ / 2 * u ≤ reserve := by
    have h := (le_div_iff₀ hu).mp (hκCap'.trans (min_le_right _ _))
    linarith only [h]
  intro MP hActivity
  subst activity
  classical
  intro ε hρvac hDegree' hsMax hRate KF hWeight hCov hMult
  have hρle : C.ρ ≤ Cvac.ρ := by linarith only [hρv, C.rho_ge_one]
  have hρε := hρle.trans hρvac
  have hDegreeReserve : 4 * Cvac.ρ * Real.sqrt s.val ≤ MP.c.val := by
    rw [div_eq_mul_inv] at hDegree'
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρvac (by norm_num))
      hu.le).trans hDegree'
  have hρReserve : 2 * C.ρ * Real.sqrt s.val ≤ MP.c.val := by
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans hDegreeReserve
    linarith only [hρle, C.rho_ge_one]
  let uvCap := min (min cB a / Real.sqrt (6 * F.shapeConstant * s.val))
    ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt s.val)
  let uvRate := uvCap / 2
  let amplitude := (s.val ^ 2)⁻¹ * (BB + Cuv + Buv) / MP.Cd
  have hCap : 0 < uvCap := by
    refine lt_min (div_pos (lt_min hcB ha) (Real.sqrt_pos.2 ?_))
      (div_pos (mul_pos (mul_pos (by norm_num) hη)
        (lt_min F.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) hHpos))))
        (Real.sqrt_pos.2 s.property))
    exact mul_pos (mul_pos (by norm_num) hHpos) s.property
  have huvr : 0 < uvRate := half_pos hCap
  have hUVReserve : 2 * uvRate ≤ uvCap := by dsimp only [uvRate]; linarith
  have hamp : 0 ≤ amplitude :=
    div_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
      (add_nonneg (add_nonneg hBB.le hCuv.le) hBuv.le)) MP.Cd_pos.le
  have hsize : (s.val ^ 2)⁻¹ * (BB + Cuv + Buv) ≤ amplitude * MP.Cd := by
    dsimp only [amplitude]
    rw [div_mul_cancel₀ _ MP.Cd_pos.ne']
  let ηTrim := aTrim.val - 2 * C.κ * Real.sqrt s.val
  have hηTrim : 0 < ηTrim := sub_pos.mpr hTrimMargin
  have hmargin' : 2 * C.κ * Real.sqrt s.val + ηTrim ≤ aTrim.val := by
    dsimp only [ηTrim]
    linarith only
  have seed := seed MP rfl C Cvac B.flowCalculus B.vacuumCalculus hκv ε hρε hρvac s.val s.val ηTrim
    s.property hsMax hηTrim hRate hDegree' hmargin' uvRate amplitude 1 huvr hamp zero_le_one
    (Or.inr hUVReserve) (half_le_self hCap.le) hsize
  refine ⟨uvRate, amplitude, huvr, hamp, ?_⟩
  let scalar := scalar MP.Cd MP.cd MP.Cd_pos
  unfold Packet6MovingMarkedSeedOn
  filter_upwards [scalar, seed] with β hScalar hSeed
  intro hβ
  obtain ⟨Nu, hSeed⟩ := hSeed hβ
  obtain ⟨Ns, hScalar⟩ := hScalar hβ
  refine ⟨max Nu Ns, ?_⟩
  intro ξ hξ w M hReady
  let D := M.chart
  let P := (E w).physicalSetup M.param
  obtain ⟨hDscale, hChi, hA, hProfile, hH, Q, L, packing, hsep, hAnchor, hV, hΔ⟩ :=
    hReady
  have hs₀ : infraredScale D.shell 0 = s.val := by simpa [infraredScale] using hDscale
  have hOuter : infraredScale D.shell 0 = P.s0.val := hs₀.trans (hscale w).symm
  have hCut := lastMode_sampledInitialCutoff_of_physicalChart (E w) M.param D
    (hDscale.trans (hscale w).symm) hA hProfile
  have hCenter (ν : Fin 2) : D.shell.p ν = physicalDispersionPointCoordinates P ν := by
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hpoints : D.shell.p = movingFirstStepFermiPoints (E w).toFast M.param := funext hCenter
  have hW := hWeight w
  have hExt (k : ℝ × ℝ) := (hMult w M.param k).trans
    (congrArg (fun t => firstStepFamilyPeriodicExternal t firstParametersProfile.toFun
      (2 * C₁.scale) k) hW.symm)
  have hmu : P.mu = kasteleynSymbol (cutOf w).cutoff.weights := by
    rw [(hcut w).1]
    funext q
    change (E w).source.chart.D.μ (physicalPlaneToComplex q) = _
    simpa only [hchart w, kasteleynFamilyChart] using
      kasteleynBareDispersion_plane w.val.toLiquidHoneycombWeights q
  have hV' := hV.trans (congrArg (fun t => coefficientRgCompensatedInitialInteraction
    (movingFirstStepPhysicalInteraction Q L packing (KF w) M.param sites MP.a MP.c MP.r
      D.shell.p hsep hAnchor).toJetKernel t M.param.val) (hscale w).symm)
  obtain ⟨hReal, hRadius⟩ := lastMode_sampledSeedGeometry_of_realizedInteraction Q L packing
    (KF w) M.param sites (E w) M.param D M.interaction hpoints (hCov w M.param) hExt
    MP.a MP.c MP.r hsep hAnchor hV'
  refine ⟨hDscale, hChi, hCut, (hcut w).1, hmu, hPlateau w M.param, hReal, hRadius,
    hH, ?_⟩
  intro T hT hN y hy S hSame
  have hSP : sourceFastSetup S.family S.member = P :=
    congrArg (fun t : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup t.1 t.2) hSame
  have hSF : S.family = (E w).toFast := congrArg Sigma.fst hSame
  have hSC (x : HexCoord) :
      (KF w).covariance.kernel M.param x = dressedSourceFastSpatialMatrixElement S.family S.member x :=
    (hCov w M.param x).trans ((congrArg (fun t : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => dressedSourceFastSpatialMatrixElement t.1 t.2 x) hSame).symm)
  have hExternal (k : ℝ × ℝ) :
      (KF w).externalMultiplier M.param k = firstStepFamilyPeriodicExternal
        (cutOf w).cutoff.weights (cutOf w).profile.toFun (2 * (cutOf w).cutoff.d.val) k := by
    rw [hMult, (hcut w).1, (hcut w).2.1, (hcut w).2.2]
  have hV'' : M.interaction = coefficientRgCompensatedInitialInteraction
      (movingFirstStepPhysicalInteraction Q L packing (KF w) M.param sites MP.a MP.c MP.r
        D.shell.p hsep hAnchor).toJetKernel (infraredScale D.shell 0)
        (sourceFastSetup S.family S.member).y := by
    rw [hs₀, hSP]
    exact hV
  obtain ⟨_, hScalarTor⟩ :=
    hScalar ξ hξ Q w M.param (KF w) M.param L packing hW (hCov w M.param)
  obtain ⟨hSum, hTuple, hScalarTor⟩ :=
    hScalarTor T hT ((le_max_right Nu Ns).trans hN) y hy S hSame
  exact hSeed ξ hξ Q T hT ((le_max_left Nu Ns).trans hN) w (KF w) hW y hy.1 hy.2.1 hy.2.2 S
    M.param hSF (hSP.symm ▸ hmu) hSC (hcut w).2.2.symm hExternal hSum hTuple M
    (by rw [hSP]; exact hOuter) hs₀.ge hs₀.le (by rw [hSP]; exact hCenter)
    (by rw [hSP]; exact hA) (by rw [hSP]; exact hProfile)
    L packing hsep hAnchor hV'' (by rw [hs₀]; exact hρReserve)
    (by rw [hs₀]; exact hκReserve) (by rw [hΔ, one_mul]; exact hScalarTor)

end

end TiltedIsing.Impl.RG.Weak51

