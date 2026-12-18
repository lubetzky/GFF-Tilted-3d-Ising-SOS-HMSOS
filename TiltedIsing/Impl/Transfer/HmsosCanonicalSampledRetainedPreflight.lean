-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledJointNormalizationRevised
public import TiltedIsing.Impl.Transfer.LastModeF54SampledRetainedPolynomial
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledJointNormalizationRevised
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFastRows
import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationFramePreflight
import TiltedIsing.Impl.Transfer.HmsosLastModeFramedSourceUVDisc
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMarkedEnvelopeTail
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeFiniteVacuum
import TiltedIsing.Impl.Transfer.LastModeF54CommonCutoff
import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantKasteleyn
import TiltedIsing.Impl.Transfer.WitnessMovingCompactFastUniform
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Compact preflight of the retained zero-source sampled frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter Set
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Fix the compact physical family and cutoff. For every realized member
at each admissible point, the same compensated interaction supplies
the two trims, ultraviolet comparison, winding, and terminal readout.
All stopping and error constants precede the compact weight and member
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
private theorem sampledPhysicalReadoutsWithPolynomialFor
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (hK : IsCompact K)
    (activity : {x : ℝ // 0 < x}) (extExponent extBound : ℝ) (hExtBound : 0 < extBound)
    (marked : RGMarkedEnvelopeBounds A) :
    ∃ dCommon > 0, ∃ p extRate : ℝ, 0 < p ∧ 0 < extRate ∧
    ∀ (B : LastModeSampledFrameCalculus A.shapeConstant),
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
      (∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      activity.val * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128 ∧
    (∀ κ, LastModeSampledSpatialBudget C₁ p extRate rowRadius s.val κ → κ ≤ κCap) ∧
    (B.flow.κ ≤ κCap → B.Supports E s →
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
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsWithPolynomialFor A K E B.lo
        (fun _ hβ _ hξ w M => LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M)
        B.flow (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) := by
  obtain ⟨dFirst, hdFirst, scalar⟩ :=
    lastMode_sampledCompactUltravioletScalar_at_nativeRate_of_physicalCutoff A marked
      hexistence hparity K hK activity
  obtain ⟨p, dOuter, extMass, extRate, hp, hdOuter, hExtMass, hExtRate, hexterior, hpress, margins⟩ :=
    lastMode_commonF54Cutoff_withExceptionalReserve_of_exteriorBounds A marked hexistence hparity
      K hK activity.val activity.val extExponent extBound activity.property activity.property hExtBound
  refine ⟨min dFirst dOuter, lt_min hdFirst hdOuter, p, extRate, hp, hExtRate, ?_⟩
  intro B E s hscale hchart cutOf C₁ hcut hExponent hMass
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hCommon hSupport
  have hFirst := hCommon.trans (min_le_left dFirst dOuter)
  obtain ⟨_, hRegularCost, hPlanarCost, hmargin, _⟩ :=
    margins C₁ hExponent hMass (hCommon.trans (min_le_right dFirst dOuter))
  obtain ⟨hPlateau, Bsc, bSc, hBsc, hbSc, scalar⟩ :=
    scalar E s.val s.property (fun w => (hscale w).ge) hchart C₁ hFirst hSupport cutOf hcut
  obtain ⟨aTrim, trimRate, a, cD, Cuv, bUV, aB, cB, BB, bB, Buv, bEx, η, sE, hTrimRate,
    ha, hcD, hCuv, hbUV, haB, hcB, hBB, hbB, hBuv, hbEx, hη, hsE, hUVSpatial, hTrimSpatial, seed⟩ :=
    lastMode_sampledUltravioletReadout_with_spatialReserve A hexistence hparity K
      (fun w => (E w).toFast) cutOf C₁ activity hcut p extMass extRate hp hExtMass hExtRate hpress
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
  refine ⟨trimRate, κCap, hTrimRate, hκCap, hpress, hRegularCost,
    fun _ h => hUVSpatial.spatialCap_le hTrimSpatial s.property h, ?_⟩
  intro hκCap' hShells
  let C := B.flow
  let Cvac := B.vacuum
  have hκv : Cvac.κ = C.κ := B.spatial_eq
  have hρv : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ := B.degree_le
  have hStop := lastMode_sampledCompactStopAt_of_forwardBound K hK E s hscale hchart
    A.shapeConstant B.lo A.shapeConstant_pos B.lo_pos (fun w M hs hχ => (hShells w M hs hχ).1)
  have stopped := lastMode_sampledStoppedReadoutsWithPolynomialFor_of_shells_and_memberCutoffAndUltraviolet
    A K E s B.lo B.inverseBound B.planarGram B.ratioCap C Cvac B.lo_pos B.inverseBound_ge_one
    B.planarGram_pos B.ratioCap_pos B.flowCalculus B.vacuumCalculus hκv hρv B.gram_eq hStop
    (fun w M hs hχ => (hShells w M hs hχ).2)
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
  have seed := seed MP rfl C Cvac B.flowCalculus B.vacuumCalculus hκv ε hρε hρvac s.val s.val ηTrim
    s.property hsMax hηTrim hRate hDegree' hmargin' uvRate amplitude 1 huvr hamp zero_le_one
    (Or.inr hUVReserve) (half_le_self hCap.le) hsize
  let Ready (β : ℝ) (hβ : β ∈ A.betaRange) (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) (w : K)
      (M : LastModeSampledNormalizationMember (E w)) :=
    LastModeRealizedSampledMemberAt hβ hξ (KF w) MP s.val sites M
  have hReady := stopped MP uvRate amplitude 1 huvr hamp zero_le_one Ready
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
    refine ⟨cutOf w, hDscale, hChi, hCut, (hcut w).1, hmu, hPlateau w M.param, hReal, hRadius, hH, ?_⟩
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
  exact ⟨Cr, Cu, hCr, hCu, hReadouts⟩

/-- The exterior cutoff cap is fixed before the first step. Use the
preselected calculus and its degree ceiling for the actual framed readout.
At the selected step only the UV spatial and temperature guards remain,
along with applicability of the common shell bounds. -/
private theorem sampledNormalizationPolynomial_preflight
    [LinearOrder FieldOccurrence]
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : Set NormalizedLiquidWeight)
    (hW : IsCompact W) (activity : {x : ℝ // 0 < x})
    (extExponent extBound : ℝ) (hExtBound : 0 < extBound) :
    ∃ N : HmsosSampledNormalizationFrameNumerics,
      ∀ (B : LastModeSampledFrameCalculus ((FH K hK).slice 0).shapeConstant)
        (S : HmsosSampledNormalizationFirstStep W N.cutoff.val extExponent extBound),
      ∃ G : HmsosSampledNormalizationFrameGuards W S.constants activity.val B,
      G.pressure = N.pressure ∧
      (∀ κ, LastModeSampledSpatialBudget S.constants N.pressure.val N.exteriorRate.val
        S.constants.rowExponent S.s.val κ → κ ≤ G.spatialCap.val) ∧
      (
      G.flow.κ ≤ G.spatialCap.val → B.Supports S.exactZero S.s →
      ∀ (MP : CoefficientRgMatchedFlowParameters), MP.c = activity →
        4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val → MP.cd < G.trimRate.val →
        ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
          LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) W S.exactZero B.lo
            (fun _ hβ _ hξ w M =>
              LastModeRealizedSampledMemberAt hβ hξ (S.family w) MP S.s.val S.sites M)
            G.flow (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu) := by
  let A := (FH K hK).slice 0
  obtain ⟨cap, hcap, p, extRate, hp, hExtRate, prepare⟩ :=
    sampledPhysicalReadoutsWithPolynomialFor
      A hexistence hparity W hW activity extExponent extBound hExtBound
      (hmsosCoefficientRgMarkedEnvelopeFamily (expandedSlopes K hK) (expandedSlopes_positive K hK))
  refine ⟨⟨⟨cap, hcap⟩, ⟨p, hp⟩, ⟨extRate, hExtRate⟩⟩, fun B S => ?_⟩
  have hs (w : W) : (S.exactZero w).s₀.val = S.s.val := congrArg Subtype.val (S.s_eq w)
  obtain ⟨Cfast, _, _, hCfast, _, _, hfast, _⟩ :=
    witnessMovingFastAndWeightedMass_uniform W hW (fun w => (S.exactZero w).toFast)
      S.s.val 3 1 S.s.property (by norm_num) one_pos (fun w => (hs w).ge) S.chart_eq
      (fun w n k => by
        have hn : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
        simpa only [one_pow, mul_one] using
          (lastMode_kasteleynSymbol_iteratedFDeriv_le_three w.val.toLiquidHoneycombWeights n k).trans
            (by nlinarith only [hn, sq_nonneg ((n.factorial : ℝ) - 1)]))
  obtain ⟨trimRate, κCap, hTrim, hκCap, hpress, hCost, hSpatial, read⟩ :=
    prepare B S.exactZero S.s hs S.chart_eq S.cut S.constants S.cut_eq S.externalExponent_le
      S.externalMass_le Cfast S.constants.rowExponent S.constants.rowMass hCfast
      S.constants.rowExponent_pos S.constants.rowMass_pos (fun w z k _ => hfast w z k)
      S.fastRows S.sites S.scale_le S.support_le
  refine ⟨⟨⟨trimRate, hTrim⟩, ⟨p, hp⟩, ⟨κCap, hκCap⟩, hpress, hCost⟩,
    rfl, hSpatial, fun hκ hShells MP hc hReserve hRate => ?_⟩
  have hε : B.vacuum.ρ ≤ B.trimParameter.val⁻¹ := by
    change B.vacuum.ρ ≤ (B.degreeCeiling.val⁻¹)⁻¹
    rw [inv_inv]
    exact le_rfl
  have hTrimReserve : 4 / B.trimParameter.val * Real.sqrt S.s.val ≤ MP.c.val := by
    change 4 / B.degreeCeiling.val⁻¹ * Real.sqrt S.s.val ≤ MP.c.val
    simpa only [div_inv_eq_mul] using hReserve
  exact read hκ hShells MP hc B.trimParameter hε hTrimReserve S.s_le_one hRate
    S.family S.weights_eq S.covariance_eq S.exterior_eq

set_option backward.isDefEq.respectTransparency false in
/-- The normalization consumer retains the full polynomial. It prepares the physical cutoff and both
stopped calculi on the compact data. A prescribed lower stop floor can
be included before the outer scale, so the same stop can serve a finite
source estimate (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
@[expose] noncomputable def hmsosSampledRetainedNormalizationConsumer_of_externalInputs
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (W : CoefficientRgCompactLiquidWeightSet)
    (stopFloor : ℝ) : HmsosSampledBulkConsumer K hK W where
  Data := HmsosSampledStoppedNormalizationData
  common F MP ord data :=
    letI := ord
    stopFloor ≤ data.lo.val ∧
      LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) _ F.exactZero data.lo.val
        (fun _ hβ _ hξ v M =>
          LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites M)
        data.C (coefficientRgMovingScale MP.Cd MP.cd) data.Cr data.Cu ∧
      (∀ w ∈ pressureWeightCoordinates '' W.weights, data.pressure.val ≤ freeDimerPressure w.toLiquidHoneycombWeights) ∧
      MP.c.val * lastMode_ultravioletExteriorCost F.constants * Real.sqrt F.constants.scale ≤
        data.pressure.val / 128 ∧
      2 * data.C.ρ * Real.sqrt F.s.val ≤ MP.c.val ∧ MP.c.val = 1 ∧
      16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.rowExponent ∧
      16 * data.C.κ * Real.sqrt F.s.val ≤ F.constants.externalExponent ∧
      384 * data.C.κ ≤ data.pressure.val
  P := fun {_ _ _} F {β} {hβ} {_} {hξ} {MP} {w} hw Q M r data =>
    letI := Q.ord
    (∃ N₀ : ℕ, LastModeSampledStoppedReadoutWithPolynomialAt hβ hξ (pressureWeightCoordinates w)
      M N₀ data.lo.val data.C (coefficientRgMovingScale MP.Cd MP.cd β) data.Cr data.Cu) ∧
    HmsosSampledNormalizationUVScalarAt hβ hξ F
      ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩ Q M r data ∧
    ∀ E, (r E).val ≤ data.pressure.val / 64
  prepare := by
    intro ord A
    letI := ord
    let U := pressureWeightCoordinates '' W.weights
    have hU : IsCompact U := hmsosCanonicalSampledWeights_compact W
    let activity : {r : ℝ // 0 < r} := ⟨1, one_pos⟩
    let H := ((FH K hK).slice 0).shapeConstant
    have hH : 0 < H := ((FH K hK).slice 0).shapeConstant_pos
    obtain ⟨N, preflight⟩ := sampledNormalizationPolynomial_preflight
      hexistence hparity K hK U hU activity A.extExponent A.extBound.val A.extBound.property
    let uvNumerics := hmsosSampledNormalizationFrameNumerics
      hexistence hparity K hK U hU activity A.extExponent A.extBound.val A.extBound.property
    obtain ⟨κCap, hκCap, spatial⟩ :=
      N.exists_spatialCap A.row.property A.exterior.property A.support.property
    obtain ⟨I, lo, cPlanar, η, sCap, C, Cv, hI, hlo, hLoFloor, hcPlanar, hη, hsCap,
      hCκ, hGram, hCvκ, hρ, hC, hCv, _, shell⟩ :=
      sampledShellBudget_of_supportBound_and_stopFloor
        A.support.val H κCap activity.val stopFloor A.support.property hH hκCap activity.property
    let B : LastModeSampledFrameCalculus H :=
      ⟨lo, I, cPlanar, η, C, Cv, hlo, hI, hcPlanar, hη, hC, hCv, hCvκ, hρ, hGram⟩
    let caps : HmsosSampledBulkConsumerCaps :=
      ⟨⟨sCap, hsCap⟩, B.degreeCeiling.val, ⟨κCap, hκCap⟩, ⟨1, one_pos⟩,
        uvNumerics.cutoff, N.cutoff, activity, 0⟩
    refine ⟨caps, fun F hf => ?_⟩
    let S : HmsosSampledNormalizationFirstStep U N.cutoff.val A.extExponent A.extBound.val :=
      { F with scale_le := hf.outer_le }
    obtain ⟨G, hPressure, hSpatial, read⟩ := preflight B S
    have hSpatialBudget := spatial S.s_le_one C.κ_pos.le hCκ hf.row_le hf.exterior_le hf.support_eq.ge
    have hκ : G.flow.κ ≤ G.spatialCap.val := hSpatial _ hSpatialBudget
    have hSupports : B.Supports S.exactZero S.s :=
      B.supports_of_physicalShells S.exactZero S.s (fun v => congrArg Subtype.val (S.s_eq v))
        S.chart_eq (by
          intro v y D hChart
          have hSupport := S.support_le v
          rw [S.s_eq v, hf.support_eq] at hSupport
          have hSupport := le_of_mul_le_mul_right hSupport S.s.property
          exact (shell v.val.toLiquidHoneycombWeights (S.exactZero v).toFast (S.chart_eq v)
            hSupport ((congrArg Subtype.val (S.s_eq v)).trans_le hf.scale_le)).2 y D hChart)
    refine ⟨G.trimRate.val / 2, half_pos G.trimRate.property, fun MP hm => ?_⟩
    have hActivity : MP.c = activity := Subtype.ext hm.activity_eq
    have hDegree : 4 * B.degreeCeiling.val * Real.sqrt S.s.val ≤ MP.c.val := by
      have hReserve := hm.degree_reserve
      rw [div_eq_mul_inv] at hReserve
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm.degree_le (by norm_num))
        (Real.sqrt_nonneg _)).trans hReserve
    have hRate := (hm.rate_le.trans (min_le_right _ _)).trans_lt (half_lt_self G.trimRate.property)
    obtain ⟨Cr, Cu, _, _, hRead⟩ := read hκ hSupports MP hActivity hDegree hRate
    let uvCap := hmsosSampledNormalizationFrameCutoffCap hexistence hparity K hK U hU
      MP.c A.extExponent A.extBound.val A.extBound.property B
    have hUVCap : S.constants.scale ≤ uvCap.val := by
      have he : uvCap.val = uvNumerics.cutoff.val := by
        dsimp only [uvCap]
        rw [hActivity]
        rfl
      rw [he]
      exact hf.first_le
    let Suv : HmsosSampledNormalizationFirstStep U uvCap.val A.extExponent A.extBound.val :=
      { S with scale_le := hUVCap }
    obtain ⟨rUV, cUV, CUV, hrUV, hcUV, hCUV, hUV⟩ :=
      hmsosLastModeFramedUVDisc_atFirstStep_of_bulkReadout hexistence hparity K hK U hU
        A.extExponent A.extBound.val A.extBound.property B MP Suv
    obtain ⟨βUV, hUVAt⟩ := eventually_atTop.mp hUV
    classical
    let uvSize (β : ℝ) (E : Finset CoefficientRgEdge) : ℕ :=
      if h : βUV ≤ β ∧ β ∈ ((FH K hK).slice β).betaRange then
        (hUVAt β h.1 h.2 E).choose else 0
    let data : HmsosSampledStoppedNormalizationData :=
      ⟨⟨lo, hlo⟩, C, Cr, Cu, G.pressure, ⟨rUV, hrUV⟩, ⟨cUV, hcUV⟩, fun E => ⟨CUV E, hCUV E⟩, uvSize⟩
    let radiusCap (E : Finset CoefficientRgEdge) : {x : ℝ // 0 < x} :=
      ⟨min (rUV / ((E.card : ℝ) + 1)) (G.pressure.val / 64),
        lt_min (div_pos hrUV (by positivity)) (by positivity [G.pressure.property])⟩
    have hRead' : LastModeSampledStoppedReadoutsWithPolynomialFor ((FH K hK).slice 0) U F.exactZero lo
        (fun _ hβ _ hξ v M =>
          LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites M)
        C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := hRead
    obtain ⟨βRead, hReadAt⟩ := eventually_atTop.mp hRead'
    have hFrameDegree : 2 * C.ρ * Real.sqrt F.s.val ≤ MP.c.val := by
      have hDegree' : 4 * B.degreeCeiling.val * Real.sqrt F.s.val ≤ activity.val := by
        simpa only [hActivity] using hDegree
      have h : (5 / 2 : ℝ) * C.ρ * Real.sqrt F.s.val < activity.val :=
        G.flowDegreeReserve F.s.property hDegree'
      have hCoeff : 2 * C.ρ ≤ (5 / 2 : ℝ) * C.ρ := by linarith only [C.rho_ge_one]
      rw [hActivity]
      exact (mul_le_mul_of_nonneg_right hCoeff (Real.sqrt_nonneg _)).trans h.le
    have hExterior : MP.c.val * lastMode_ultravioletExteriorCost F.constants *
        Real.sqrt F.constants.scale ≤ G.pressure.val / 128 := by
      rw [hActivity]
      exact G.exteriorCost_le
    have hSpatialPressure : 384 * C.κ ≤ G.pressure.val := by
      rw [hPressure]
      exact hSpatialBudget.pressure
    refine ⟨data, radiusCap, ⟨hLoFloor, hRead', G.pressure_le, hExterior, hFrameDegree,
      hm.activity_eq, hSpatialBudget.row, hSpatialBudget.exterior, hSpatialPressure⟩, max βRead βUV,
      fun r hr β hβRead hβ ξ hξ w hw Q hOrd h => ?_⟩
    let v : U := ⟨pressureWeightCoordinates w, ⟨w, hw, rfl⟩⟩
    let Ready (order : LinearOrder FieldOccurrence) : Prop :=
      letI := order
      LastModeRealizedSampledMemberAt hβ hξ (F.family v) MP F.s.val F.sites h.choose
    have hReady : Ready ord := Eq.mp (congrArg Ready hOrd) h.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hβRead' : max βRead βUV ≤ β := (le_max_right _ _).trans hβRead
    obtain ⟨N₀, hN₀⟩ := hReadAt β ((le_max_left _ _).trans hβRead') hβ
    refine ⟨⟨N₀, hN₀ ξ hξ v h.choose hReady⟩, ?_,
      fun E => (hr E).trans (min_le_right _ _)⟩
    have hRadius (E : Finset CoefficientRgEdge) : (r E).val ≤ rUV / ((E.card : ℝ) + 1) :=
      (hr E).trans (min_le_left _ _)
    let Read (order : LinearOrder FieldOccurrence) :=
      letI := order
      HmsosSampledNormalizationUVScalarAt hβ hξ F v Q h.choose r data
    have hScalar : Read ord := by
      refine ⟨hRadius, ?_⟩
      intro E T hT hSize y hy stop hSame split n out L packing a ha _part hSum
      have hβUV : βUV ≤ β := (le_max_right _ _).trans hβRead'
      let hUVrow := hUVAt β hβUV hβ E
      have hSizeUV : hUVrow.choose ≤ (T.scale : ℕ) := by
        have he : data.uvSize β E = hUVrow.choose := by
          dsimp only [data, uvSize, hUVrow]
          rw [dite_eq_left (And.intro hβUV hβ)]
        rwa [he] at hSize
      exact hUVrow.choose_spec ξ hξ split v h.choose T hT hSizeUV y hy stop hSame out L packing
        Q.kernel a (ha.trans (hRadius E)) hSum
    exact Eq.mp (congrArg Read hOrd.symm) hScalar

end TiltedIsing.Impl.Transfer
