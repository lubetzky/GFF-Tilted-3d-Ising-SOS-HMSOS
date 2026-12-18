-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeFiniteVacuum
import TiltedIsing.Impl.Transfer.LastModeMatchedFixedWeightExactZero
import TiltedIsing.Impl.Transfer.LastModeF54CommonCutoff
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Canonical normalization from a common realized physical sampled family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped ENNReal Topology

/-- The compact physical readouts at the matched parameters. The geometry
and the selected member are shared by the canonical normalization and
the boundary-character estimate (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
structure LastModeSampledPhysicalReadoutFamily
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (MP : CoefficientRgMatchedFlowParameters) where
  exactZero : W → DressedDispersionSourceExactZeroFamily
  s : ℝ
  lo : ℝ
  s_pos : 0 < s
  lo_pos : 0 < lo
  scale_le : ∀ w, s ≤ (exactZero w).s₀.val
  chart_eq : ∀ w, (exactZero w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights
  member : ∀ β : ℝ, β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
    ∀ w : W, LastModeSampledNormalizationMember (exactZero w)
  constants : JetFlowConstants
  Cr : ℝ
  Cu : ℝ
  Cr_nonneg : 0 ≤ Cr
  Cu_nonneg : 0 ≤ Cu
  readout : LastModeSampledStoppedReadouts A W exactZero lo member constants
    (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu

set_option backward.isDefEq.respectTransparency false in
/-- Fix the compact physical family and cutoff. For every realized member
at each admissible point, the same compensated interaction supplies
the two trims, ultraviolet comparison, winding, and terminal readout.
All stopping and error constants precede the compact weight and member
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem lastMode_sampledPhysicalReadoutsFor_of_compensatedFamily
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (marked : RGMarkedEnvelopeBounds A) :
    ∃ dCommon > 0,
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (E w).s₀.val = s.val)
    (hchart : ∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (_hExtExponent : C₁.externalExponent ≤ extExponent) (_hExtMass : C₁.externalMass ≤ extBound)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (E w).toFast z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (κMax : ℝ) (hκMax : 0 < κMax)
    (_hCommon : C₁.scale ≤ dCommon)
    (_hSupport : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale),
    ∃ (C Cvac : JetFlowConstants) (aTrim : {x : ℝ // 0 < x})
      (trimRate a cD Cuv bUV aB cB BB bB Buv bEx η sE Bsc bSc : ℝ),
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      0 < trimRate ∧ 0 < a ∧ 0 < cD ∧ 0 < Cuv ∧ 0 < bUV ∧ 0 < aB ∧ 0 < cB ∧
      0 < BB ∧ 0 < bB ∧ 0 < Buv ∧ 0 < bEx ∧ 0 < η ∧ 0 < sE ∧ 0 < Bsc ∧ 0 < bSc ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (_hDegreeReserve : 4 * Cvac.ρ * Real.sqrt s.val ≤ MP.c.val),
    s.val ≤ 1 → MP.cd < trimRate →
    ∀ (KF : ∀ w : K, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁),
    (∀ w, (KF w).weights = w.val.toLiquidHoneycombWeights) →
    (∀ w z x, (KF w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
    (∀ w z k, (KF w).externalMultiplier z k =
      firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
        (2 * C₁.scale) k) →
    ∃ lo Cr Cu : ℝ, 0 < lo ∧ 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsFor A K E lo
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M)
        C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  obtain ⟨dFirst, hdFirst, scalar⟩ :=
    lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff A marked
      hexistence hparity K hK activity
  obtain ⟨p, dOuter, extMass, extRate, hp, hdOuter, hExtMass, hExtRate, hexterior, hpress, margins⟩ :=
    lastMode_commonF54Cutoff_withExceptionalReserve_of_exteriorBounds A marked hexistence hparity
      K hK activity.val activity.val extExponent extBound activity.property activity.property hExtBound
  refine ⟨min dFirst dOuter, lt_min hdFirst hdOuter, ?_⟩
  intro E s hscale hchart cutOf C₁ hcut hExponent hMass
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites κMax hκMax hCommon hSupport
  have hFirst := hCommon.trans (min_le_left dFirst dOuter)
  obtain ⟨_, hRegularCost, hPlanarCost, hmargin, _⟩ :=
    margins C₁ hExponent hMass (hCommon.trans (min_le_right dFirst dOuter))
  obtain ⟨hPlateau, Bsc, bSc, hBsc, hbSc, scalar⟩ :=
    scalar E s.val s.property (fun w => (hscale w).ge) hchart C₁ hFirst hSupport cutOf hcut
  obtain ⟨aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, hTrimRate,
    ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE, seed⟩ :=
    lastMode_sampledUltravioletReadout_of_matchedEndpoint A hexistence hparity K
      (fun w => (E w).toFast) cutOf C₁ activity hcut p extMass extRate hp hExtMass hExtRate hpress
      hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites
      hRegularCost hPlanarCost
  let u := Real.sqrt s.val
  let reserve := min (min cD (sE / 2)) aB
  let κCap := min κMax (min (aTrim.val / (4 * u)) (2 * reserve / u))
  have hu : 0 < u := Real.sqrt_pos.2 s.property
  have hReserve : 0 < reserve := lt_min (lt_min hcD (half_pos hsE)) haB
  have hκCap : 0 < κCap := lt_min hκMax
    (lt_min (div_pos aTrim.property (mul_pos (by norm_num) hu))
      (div_pos (mul_pos (by norm_num) hReserve) hu))
  obtain ⟨lo, C, Cvac, hlo, hκCap', hκv, hρv, hcalc, hcalcVac, stopped⟩ :=
    lastMode_sampledStoppedReadoutsFor_of_memberAndUltraviolet A K hK E s hscale hchart κCap hκCap
  have hκMax' : C.κ ≤ κMax := hκCap'.trans (min_le_left _ _)
  have hTrimMargin : 2 * C.κ * u < aTrim.val := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hu)).mp
      (hκCap'.trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith only [h, aTrim.property]
  have hκReserve : C.κ / 2 * u ≤ reserve := by
    have h := (le_div_iff₀ hu).mp (hκCap'.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  refine ⟨C, Cvac, aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, Bsc, bSc,
    hκMax', hκv, hρv, hTrimRate, ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE,
    hBsc, hbSc, ?_⟩
  intro MP hActivity
  subst activity
  classical
  intro hDegreeReserve hsMax hRate KF
    hWeight hCov hMult
  have hρvac' : 1 < Cvac.ρ := by linarith only [hρv, C.rho_ge_one]
  have hρle : C.ρ ≤ Cvac.ρ := by linarith only [hρv, C.rho_ge_one]
  obtain ⟨ε, hρvac, hDegree⟩ :=
    (lastMode_exists_endpointDegreeParameter_iff Cvac.ρ (MP.c.val / u) hρvac').2
      ((le_div_iff₀ hu).2 hDegreeReserve)
  have hρε := hρle.trans hρvac
  have hDegree' : 4 / ε.val * Real.sqrt s.val ≤ MP.c.val := (le_div_iff₀ hu).1 hDegree
  have hρReserve : 2 * C.ρ * Real.sqrt s.val ≤ MP.c.val := by
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans hDegreeReserve
    linarith only [hρle, C.rho_ge_one]
  let uvCap := min (min cB a / Real.sqrt (6 * A.shapeConstant * s.val))
    ((2 * η * min A.cstar (18 * A.shapeConstant)⁻¹) / Real.sqrt s.val)
  let uvRate := uvCap / 2
  let amplitude := (s.val ^ 2)⁻¹ * (BB + Cuv + Buv) / MP.Cd
  have hCap : 0 < uvCap := by
    refine lt_min (div_pos (lt_min hcB ha) (Real.sqrt_pos.2 ?_))
      (div_pos (mul_pos (mul_pos (by norm_num) hη)
        (lt_min A.cstar_pos (inv_pos.mpr (mul_pos (by norm_num) A.shapeConstant_pos))))
        (Real.sqrt_pos.2 s.property))
    exact mul_pos (mul_pos (by norm_num) A.shapeConstant_pos) s.property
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
  have seed := seed MP rfl C Cvac hcalc hcalcVac hκv ε hρε hρvac s.val s.val ηTrim
    s.property hsMax hηTrim hRate hDegree' hmargin' uvRate amplitude 1 huvr hamp zero_le_one
    (Or.inr hUVReserve) (half_le_self hCap.le) hsize
  let Ready (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : K)
      (M : LastModeSampledNormalizationMember (E w)) :=
    LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M
  have hReady := stopped MP uvRate amplitude 1 huvr hamp zero_le_one cutOf Ready
  have scalar := scalar MP.Cd MP.cd MP.Cd_pos
  obtain ⟨Cr, Cu, hCr, hCu, hReadouts⟩ := hReady (by
    filter_upwards [scalar, seed] with β hScalar hSeed
    intro hβ
    obtain ⟨Nu, hSeed⟩ := hSeed hβ
    obtain ⟨Ns, hScalar⟩ := hScalar hβ
    refine ⟨max Nu Ns, ?_⟩
    intro ξ hξ w M hMember
    let D := M.chart
    let P := (E w).physicalSetup M.param
    obtain ⟨hDscale, hChi, hA, hProfile, hH, Q, L, packing, hsep, hAnchor, hV, hΔ⟩ :=
      hMember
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
    refine ⟨hDscale, hChi, hCut, (hcut w).1, hmu, hPlateau w M.param, hReal, hRadius, hH, ?_⟩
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
      (by rw [hs₀]; exact hκReserve) (by rw [hΔ, one_mul]; exact hScalarTor))
  exact ⟨lo, Cr, Cu, hlo, hCr, hCu, hReadouts⟩

/-- Select one realized sampled family from the uniform finite readout. -/
theorem lastMode_sampledPhysicalReadouts_of_realizedSampledPhysicalFamily
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (marked : RGMarkedEnvelopeBounds A) :
    ∃ dCommon > 0,
    ∀ (E : K → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (E w).s₀.val = s.val)
    (hchart : ∀ w, (E w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (_hExtExponent : C₁.externalExponent ≤ extExponent) (_hExtMass : C₁.externalMass ≤ extBound)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (E w).toFast z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (κMax : ℝ) (hκMax : 0 < κMax)
    (_hCommon : C₁.scale ≤ dCommon)
    (_hSupport : ∀ w, firstStepFamilyMovingSupportConstant (E w).source * (E w).s₀.val ≤ C₁.scale),
    ∃ (C Cvac : JetFlowConstants) (aTrim : {x : ℝ // 0 < x})
      (trimRate a cD Cuv bUV aB cB BB bB Buv bEx η sE Bsc bSc : ℝ),
      C.κ ≤ κMax ∧ Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      0 < trimRate ∧ 0 < a ∧ 0 < cD ∧ 0 < Cuv ∧ 0 < bUV ∧ 0 < aB ∧ 0 < cB ∧
      0 < BB ∧ 0 < bB ∧ 0 < Buv ∧ 0 < bEx ∧ 0 < η ∧ 0 < sE ∧ 0 < Bsc ∧ 0 < bSc ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (_hDegreeReserve : 4 * Cvac.ρ * Real.sqrt s.val ≤ MP.c.val),
    s.val ≤ 1 → MP.cd < trimRate →
    ∀ (KF : ∀ w : K, FirstStepFamilyData (DressedSourceParameter (E w).s₀.val (E w).bStar) C₁),
    (∀ w, (KF w).weights = w.val.toLiquidHoneycombWeights) →
    (∀ w z x, (KF w).covariance.kernel z x = dressedSourceFastSpatialMatrixElement (E w).toFast z x) →
    (∀ w z k, (KF w).externalMultiplier z k =
      firstStepFamilyPeriodicExternal w.val.toLiquidHoneycombWeights firstParametersProfile.toFun
        (2 * C₁.scale) k) →
    (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : K),
      ∃ M, LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M) →
    (∀ᶠ β : ℝ in atTop, β ∉ A.betaRange) ∨
      Nonempty (LastModeSampledPhysicalReadoutFamily A K MP) := by
  obtain ⟨cap, hcap, prepare⟩ := lastMode_sampledPhysicalReadoutsFor_of_compensatedFamily
    A hexistence hparity K hK activity extExponent extBound hExtBound marked
  refine ⟨cap, hcap, fun E s hscale hchart cutOf C₁ hcut hExp hMass Cfast rowRadius rowMass
    hCfast hrowRadius hrowMass hfast hrow sites κMax hκMax hCommon hSupport => ?_⟩
  obtain ⟨C, Cvac, aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, Bsc, bSc,
    hκ, hκv, hρ, ht, ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE,
    hBsc, hbSc, read⟩ := prepare E s hscale hchart cutOf C₁ hcut hExp hMass
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites κMax hκMax hCommon hSupport
  refine ⟨C, Cvac, aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, Bsc, bSc,
    hκ, hκv, hρ, ht, ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE,
    hBsc, hbSc, ?_⟩
  intro MP hActivity hDegree hsMax hRate KF hWeight hCov hMult hRealized
  let Realized (β : ℝ) := ∀ (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : K),
    ∃ M, LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M
  by_cases hReference : ∃ β, β ∈ A.betaRange ∧ Realized β
  swap
  · left
    filter_upwards [hRealized] with β hRealized
    intro hβ
    exact (hReference ⟨β, hβ, hRealized⟩).elim
  obtain ⟨β₀, hβ₀, hReference⟩ := hReference
  obtain ⟨member, hMember⟩ :=
    lastMode_selectRealizedSampledFamily A E KF MP s.val sites β₀ hβ₀ (hReference hβ₀) hRealized
  obtain ⟨lo, Cr, Cu, hlo, hCr, hCu, hReadouts⟩ :=
    read MP hActivity hDegree hsMax hRate KF hWeight hCov hMult
  exact Or.inr ⟨⟨E, s.val, lo, s.property, hlo, fun w => (hscale w).ge, hchart,
    member, C, Cr, Cu, hCr, hCu, hReadouts.select member hMember⟩⟩

end TiltedIsing.Impl.Transfer
