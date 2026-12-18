-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3Cards
public import TiltedIsing.Impl.RG.WitnessMovingDiagSeedMax
import TiltedIsing.Impl.RG.WitnessMovingC3UVScalar
import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
import TiltedIsing.Impl.RG.WitnessMovingDiagLeaves
import Mathlib.Tactic

/-! # Finite-torus marked seeds on the realized C.3 members -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open scoped Classical ENNReal FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Assemble the ultraviolet scalar and the physical trims at the same
C.3 member on every admitted diagonal slice. -/
theorem packet6MovingMarkedSeedOn_of_diagonalLeavesC3
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ)) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (m : CoefficientRgMarkedEnvelopeFamily F) :
    ∃ dCommon p extRate : ℝ, 0 < dCommon ∧ 0 < p ∧ 0 < extRate ∧
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (_hscale : ∀ w, (E w).s₀.val = s.val)
    (_hchart : ∀ w, (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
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
      Packet6MovingMarkedSeedOnC3 F.slice F.shapeConstant K E s cutOf B MP uvRate amplitude 1
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAtC3 hβ hξ (KF w) MP s.val sites M)) := by
  obtain ⟨dFirst, hdFirst, scalar⟩ :=
    lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff_diagC3.{0}
      F hHpos m hexistence hparity K hK activity
  have hLeafE := packet6SampledUVReadoutAllE.{0} F hHpos hexistence hparity K activity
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
  unfold Packet6MovingMarkedSeedOnC3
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
    simpa only [hchart w, kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData,
      kasteleynFamilyChart] using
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

/-- Use the common shape bound `max 1 F.shapeConstant` for all slices. -/
theorem packet6MovingMarkedSeedOn_of_diagonalLeaves_maxShapeC3
    [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily (ℝ × ℝ))
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (m : CoefficientRgMarkedEnvelopeFamily F) :
    ∃ dCommon p extRate : ℝ, 0 < dCommon ∧ 0 < p ∧ 0 < extRate ∧
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (_hscale : ∀ w, (E w).s₀.val = s.val)
    (_hchart : ∀ w, (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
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
    (∀ (B : LastModeSampledFrameCalculus (max 1 F.shapeConstant)), B.flow.κ ≤ κCap →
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
      Packet6MovingMarkedSeedOnC3 F.slice (max 1 F.shapeConstant) K E s cutOf B MP uvRate amplitude 1
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAtC3 hβ hξ (KF w) MP s.val sites M)) :=
  packet6MovingMarkedSeedOn_of_diagonalLeavesC3 (packet6FamilyMaxShape F) (lt_max_of_lt_left one_pos)
    hexistence hparity K hK activity extExponent extBound hExtBound (packet6MarkedFamilyMaxShape m)

end

end TiltedIsing.Impl.RG.Weak51
