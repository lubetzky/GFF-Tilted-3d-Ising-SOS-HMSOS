-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalFrame
public import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSelected
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.Transfer.LastModeF54SampledUltravioletSpatialReserve
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeFiniteVacuum
import TiltedIsing.Impl.Transfer.LastModeF54CommonCutoff
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # Framed stopped readouts from a common compensated sampled family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped ENNReal Topology

/-- The stopped constants chosen before the initial bulk scale.
The flow and vacuum calculi use the same spatial exponent. -/
structure LastModeSampledFrameCalculus (H : ℝ) where
  lo : ℝ
  inverseBound : ℝ
  planarGram : ℝ
  ratioCap : ℝ
  flow : JetFlowConstants
  vacuum : JetFlowConstants
  lo_pos : 0 < lo
  inverseBound_ge_one : 1 ≤ inverseBound
  planarGram_pos : 0 < planarGram
  ratioCap_pos : 0 < ratioCap
  flowCalculus : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel flow
  vacuumCalculus : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel vacuum
  spatial_eq : vacuum.κ = flow.κ
  degree_le : (5 / 4 : ℝ) * flow.ρ ≤ vacuum.ρ
  gram_eq : flow.cΓ = lastMode_physicalShellGramCost H inverseBound lo flow.c₁ planarGram

/-- Applicability of the fixed calculus to the selected exact-zero family. -/
@[expose] def LastModeSampledFrameCalculus.Supports
    {H : ℝ} (B : LastModeSampledFrameCalculus H) {W : Set NormalizedLiquidWeight}
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x}) : Prop :=
  ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
    M.chart.shell.dStar.val = s.val → M.chart.shell.chi = honeycombShellCutoff →
      Real.sqrt 2 * ‖M.chart.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B.lo ∧
      LastModeSampledFrameShellsAt M H B.lo B.inverseBound B.planarGram B.ratioCap B.flow B.vacuum

/-- Specialize physical chart shell bounds to the sampled members of the
selected first step, using the same chart, ratios and shell integration. -/
theorem LastModeSampledFrameCalculus.supports_of_physicalShells
    {H : ℝ} (B : LastModeSampledFrameCalculus H) {W : Set NormalizedLiquidWeight}
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (shells : ∀ (w : W) (y : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      S2PhysicalChart (F w).toFast y D →
      Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B.lo ∧
      ‖jetAdaptedMomentumInverse D‖ ≤ B.inverseBound ∧
      ∀ history : SourceCriticalHistory,
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
        let g := criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
          R.z R.Z false
        let ζ j := 1 + (R.z (j + 1) : ℂ)
        (∀ j, |R.z (j + 1)| ≤ B.ratioCap) →
        LastModeSampledF54ShellBudget D g ζ H B.lo B.flow ∧
        (∀ j, SourceRGShellBounds D j B.flow.κ B.flow.c₁ B.planarGram (g j)) ∧
        ∀ j, ‖ζ j - 1‖ ≤ B.vacuum.ε₀ ∧
          SourceRGShellBounds D j B.vacuum.κ B.vacuum.c₁ B.vacuum.cΓ (g j)) :
    B.Supports F s := by
  intro w M hs hχ
  let P := (F w).physicalSetup M.param
  have hA (q : ℝ × ℝ) : M.chart.A q = physicalDispersionCoordinateMap P q := by
    rw [M.coordinate_eq]
    change dressedSourceAdaptedCoordinateMap (F w).toSmall M.param q =
      physicalDispersionCoordinateMap P q
    simp [P, dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
      DressedDispersionSourceExactZeroFamily.physicalSetup, physicalDispersionCoordinateMap]
  have hp : M.chart.shell.p = movingFirstStepFermiPoints (F w).toFast M.param := by
    funext ν
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hχP : P.chi = honeycombShellCutoff := by
    change (F w).source.chart.chi = _
    rw [hchart w]
    rfl
  have hc : S2PhysicalChart (F w).toFast M.param M.chart := by
    refine ⟨Subtype.ext (hs.trans (hscale w).symm), hp, congrFun M.symbol_eq, ?_, hA,
      congrFun (hχ.trans hχP.symm)⟩
    intro q
    rw [M.chart.linear_plus_coordinates, hA q]
    change ((physicalDispersionLinearPlus P q).re : ℂ) +
      Complex.I * ((physicalDispersionLinearPlus P q).im : ℂ) = physicalDispersionLinearPlus P q
    simpa only [mul_comm Complex.I] using Complex.re_add_im (physicalDispersionLinearPlus P q)
  obtain ⟨hForward, hInv, hShell⟩ := shells w M.param M.chart hc
  exact ⟨hForward, fun hz => ⟨hInv, hShell M.history hz⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Fix the compact physical family and cutoff. For every realized member
at each admissible point, the same compensated interaction supplies
the two trims, ultraviolet comparison, winding, and terminal readout.
All stopping and error constants precede the compact weight and member
(the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem lastMode_sampledPhysicalReadoutsWithFrameFor_of_compensatedFamily_and_shells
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
      LastModeSampledStoppedReadoutsWithFrameFor A K E B.lo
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
  have stopped := lastMode_sampledStoppedReadoutsWithFrameFor_of_shells_and_memberCutoffAndUltraviolet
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

end TiltedIsing.Impl.Transfer
