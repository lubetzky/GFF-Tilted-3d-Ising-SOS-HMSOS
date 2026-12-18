-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3Cards
public import TiltedIsing.Impl.RG.WitnessMovingNormSeed
public import TiltedIsing.Impl.Transfer.LastModeF54SampledFramedStopC3
import TiltedIsing.Impl.RG.WitnessMovingC3Determinant
import TiltedIsing.Impl.RG.BulkFirstStepRates
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import Mathlib.Tactic

/-! # Canonical normalization of the framed moving C.3 members -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3 MeasureTheory
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Construct the framed stopped readout from the C.3 seed and physical shell budgets. -/
theorem packet6_sampledStoppedReadoutsWithFrameOn_of_shells_and_memberCutoffAndUltravioletC3
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (W : Set NormalizedLiquidWeight)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (lo I cPlanar εs : ℝ) (C Cvac : JetFlowConstants)
    (hlo : 0 < lo) (hI : 1 ≤ I) (hcPlanar : 0 < cPlanar) (hεs : 0 < εs)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (hGram : C.cΓ = lastMode_physicalShellGramCost H I lo C.c₁ cPlanar)
    (hStop : LastModeSampledCompactStopAtC3 F s H lo)
    (shells : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = unitProfile →
      LastModeSampledFrameShellsAt M H lo I cPlanar εs C Cvac) :
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
      (cutOf : W → TorusFirstStepCutoff),
    Packet6MovingMarkedSeedOnC3 sl H W F s cutOf ⟨lo, I, cPlanar, εs, C, Cvac,
      hlo, hI, hcPlanar, hεs, hcalc, hcalcVac, hκ, hρ, hGram⟩ MP uvRate amplitude Cuv Ready →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N₀ : ℕ,
        ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
          Ready β hβ ξ hξ w M →
          LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C
            (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu ∧
          LastModeSampledQuadraticConverges M.chart M.history ∧
          IntegrableOn (fun k : ℝ × ℝ =>
            Real.log ‖rgDressedFourierDispersion ((F w).physicalSetup M.param) (rgFourierProjection k)‖)
            (Set.Icc (-Real.pi) Real.pi ×ˢ Set.Icc (-Real.pi) Real.pi) := by
  obtain ⟨Iterm, slope, cTerm, εq, K₂, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := hStop
  intro MP uvRate amplitude Cuv hRate hAmp hCuv Ready cutOf hmember
  unfold Packet6MovingMarkedSeedOnC3 at hmember
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨ε, Cv, Cbulk, Ct, hε, hCv, _, hCt, readout⟩ :=
    packet6_sampledZeroSource_of_memberSeedAndQuadrature_uniform (Ξ := ℝ × ℝ) H hH MP lo (2 * lo) I Iterm cPlanar slope cTerm
      hlo hhi hI hcPlanar hslope.le hIterm.le hcTerm C Cvac hGram hcalc hcalcVac hκ hρ
      uvRate amplitude hRate hAmp
  let Cpair := ‖((monomialBasis 2).coord {0, 2}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord {1, 3}).toContinuousLinearMap‖ +
    ‖((monomialBasis 2).coord Finset.univ).toContinuousLinearMap‖
  let Cr := Cuv + Cv + K * MP.C + Ct
  let Cu := Cpair * Ct
  have hCr : 0 ≤ Cr :=
    add_nonneg (add_nonneg (add_nonneg hCuv hCv.le) (mul_nonneg hK MP.C_pos.le)) hCt.le
  have hCu : 0 ≤ Cu := by dsimp [Cu, Cpair]; positivity
  refine ⟨Cr, Cu, hCr, hCu, ?_⟩
  let δ := coefficientRgMovingScale MP.Cd MP.cd
  let e := min (min 1 ε) (min ((min C.ε₀ Cvac.ε₀) / (2 * max 1 MP.C))
    (min (min εs εq / MP.C) ((MP.C + 1)⁻¹)))
  have hB : 0 < 2 * max 1 MP.C :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have he : 0 < e := lt_min (lt_min one_pos hε)
    (lt_min (div_pos (lt_min C.epsilon_pos Cvac.epsilon_pos) hB)
      (lt_min (div_pos (lt_min hεs hεq) MP.C_pos)
        (inv_pos.mpr (add_pos MP.C_pos one_pos))))
  have hδ := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hsmall := hδ.eventually_le_const he
  obtain ⟨Nlarge, hNlarge⟩ := exists_nat_gt (H ^ 2 / 4)
  filter_upwards [hmember, hsmall] with β hmem hsmall
  change δ β ≤ e at hsmall
  have hδpos : 0 < δ β := mul_pos MP.Cd_pos (Real.exp_pos _)
  have hδ₁ : δ β ≤ 1 := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ β ≤ ε := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsmallBoth : 2 * max 1 MP.C * δ β ≤ min C.ε₀ Cvac.ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp
      (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδsq : (δ β) ^ 2 ≤ δ β := by nlinarith only [hδ₁, hδpos.le, mul_nonneg hδpos.le (sub_nonneg.mpr hδ₁)]
  have hη : 0 ≤ MP.C * (δ β) ^ 2 := mul_nonneg MP.C_pos.le (sq_nonneg _)
  have hηsmall : MP.C * (δ β) ^ 2 ≤ min εs εq := by
    have h := (le_div_iff₀ MP.C_pos).mp
      (hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    exact (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le).trans (by simpa only [mul_comm] using h)
  have hηlt : MP.C * (δ β) ^ 2 < 1 := by
    linarith only [hηsmall.trans ((min_le_right _ _).trans hquarter)]
  intro hβ
  obtain ⟨Nu, hNu⟩ := hmem hβ
  refine ⟨max Nu (max Ns Nlarge), ?_⟩
  intro ξ hξ w M hReady
  let D := M.chart
  let P := (F w).physicalSetup M.param
  let cut := cutOf w
  obtain ⟨hscaleD, hchi, hcut, hw, hmu, hplateau, hReal, ⟨RQI, hPoint, hBall, hRad⟩,
    hh, huv⟩ := hNu ξ hξ w M hReady
  obtain ⟨hStep, hLocal, hHistory, hRatio, limit, hFlow, hLimit⟩ := hh
  obtain ⟨hZ, hInvTerm, hSlope, hDensity, hConvergence, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    shells w M hscaleD hchi (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  refine ⟨⟨hZ, hz, ?_⟩, hConvergence,
    rgDressedFourierDispersion_log_integrableOn_momentumSquare (F w) M.param⟩
  intro T hT hN y hy
  have hShape := hshape β hβ T hT
  have hSize : H ^ 2 / 4 ≤ (T.scale : ℝ) :=
    hNlarge.le.trans (Nat.cast_le.mpr ((le_max_right Ns Nlarge).trans ((le_max_right _ _).trans hN)))
  obtain ⟨S, hSame, hloS, hhiS, hNorm, hq, hp, hNear, hStop, hDistinct, hScale, hDet,
    hDen, hDenTerm, ω, hActive, hQuad⟩ :=
    stopAt T hShape ((le_max_left Ns Nlarge).trans ((le_max_right _ _).trans hN)) y
  have hFast : sourceFastSetup S.family S.member = P :=
    congrArg (fun x : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup x.1 x.2) hSame
  have hCenter (ν : Fin 2) : D.shell.p ν = physicalDispersionPointCoordinates P ν := by
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hZeros (k : FourierTorus) : rgDressedFourierDispersion P k = 0 ↔
      k = rgFourierProjection (D.shell.p 0) ∨ k = rgFourierProjection (D.shell.p 1) := by
    rw [hCenter 0, hCenter 1]
    exact rgDressedFourierDispersion_zero_iff (F w) M.param k
  obtain ⟨hTrim, hTrimVac, hSeedData⟩ := huv T hT ((le_max_left _ _).trans hN) y hy S hSame
  -- The batch-51 seed also carries a separate bound on the planar scalar.
  try
    have hΔuv : ‖M.ultravioletScalar‖ ≤ Cuv * δ β := hSeedData.1
    have hSeedData := hSeedData.2
  obtain ⟨hPhase, hVfin, Xuv, hSum, hUVscalar, hErr, hBalanced, hSeed⟩ := hSeedData
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hFactor (b : ℝ) (hb : 0 ≤ b) : b * (MP.C * (δ β) ^ 2) ≤ (b * MP.C) * δ β := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le) hb
  let out := torusFirstStepImageSiteEquiv T
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  let readTail := readout (sl β) (hshape β hβ) β hβ ξ hξ D M.interaction M.history
    hBudget hStep hReal hHistory hSlope hRatio hδ₁ hδε hηlt hsmallBoth limit hFlow hLimit
    (fun j => (hShellVac j).2) hTrim hTrimVac T hT hSize y hy S cut out grid site ω
    hloS hhiS (by rw [hFast]; exact hplateau) (by rw [hFast]; exact hCenter)
    (hcut.trans (congrArg physicalDispersionAdaptedCutoff hFast.symm))
    (M.symbol_eq.trans (congrArg physicalDressedDispersion hFast.symm)) hActive hp hNear hq hStop
    hZ hScale hz hDen hDenTerm (by rw [hFast]; exact hDet) (hFast ▸ hmu)
    (by rw [hFast]; exact hZeros) hDistinct hSum hθ hτ RQI Xuv hPoint hBall hRad hLocal
    hPhase hVfin hErr hBalanced hSeed hInv hShell hInvTerm M.ultravioletScalar Cuv
    (K * MP.C) (K₂ * MP.C)
  have hDensity' := hDensity.trans (hFactor K₂ hK₂)
  have hQuad' := hQuad.trans (hFactor K hK)
  first
  | obtain ⟨_, result⟩ := readTail hDensity' hUVscalar hQuad'
  | obtain ⟨_, result⟩ := readTail hΔuv hDensity' hUVscalar hQuad'
  obtain ⟨data, hplus, hminus, hmode₀, hmode₁, up, um, v, hAct, hAct_eq, hFourier⟩ := result
  refine ⟨S, hSame, hloS, hhiS, hStop, hScale, hNorm, ⟨data.plusZero, data.minusZero, ?_, data.plusMode, data.minusMode,
    data.plusMode_nearest, data.minusMode_nearest, data.modes_ne, data.prefactor, data.action,
    data.action_shape, ?_, ?_⟩, hplus, hminus, hmode₀, hmode₁, up, um, v, hAct, hAct_eq, ?_⟩
  · dsimp only [P] at hFast
    simpa only [hFast] using data.zeros
  · dsimp only [Cr, δ, D, P] at hFast ⊢
    rw [← hFast]
    exact data.prefactor_formula
  · rw [← hw]
    exact data.partition_formula
  · obtain ⟨r, hr, hphase⟩ := hFourier
    refine ⟨r, hr, ?_⟩
    dsimp only [P] at hFast
    simpa only [hFast] using hphase

set_option backward.isDefEq.respectTransparency false in
/-- Compare the stopped readouts with the canonical partition on the designated tori. -/
theorem packet6_canonicalNormalizationOn_of_stoppedReadoutsWithFrameC3
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hDle : ∀ β, β ∈ (sl β).betaRange → (sl β).shapeConstant ≤ H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (Tgood : RGTorusShape → Prop)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s lo : ℝ) (hs : 0 < s) (hlo : 0 < lo)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hrec : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, Tgood T → ∀ w : W,
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (Cr Cu : ℝ)
    (hread : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu) :
    ∃ cl Cu' : ℝ, 0 < cl ∧ 0 < Cu' ∧ ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hx : ξ ∈ (sl β).parameterRange) (w : W) (m : LastModeSampledNormalizationMember (F w)),
        Ready β hb ξ hx w m →
        let P := (F w).physicalSetup m.param
        let Dk := rgDressedFourierDispersion P
        let Δ := lastMode_sampledBulkScalar m.chart m.interaction m.history C.ρ C.cΓ m.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ (sl β).tori), Tgood T → N ≤ (T.scale : ℕ) →
          let Z := ∑' M : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight ((sl β).torusCoefficient β ξ T hT) w.val.toLiquidHoneycombWeights M
          let bulk := rgDeletedDeterminantNormalization T Dk Δ
          cl * bulk ≤ Z ∧ Z ≤ Cu' * bulk := by
  classical
  obtain ⟨_, _, c, A, B, _, _, hc, hA, hB, hgeometry⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloorC3 W hW F s hs hscale hchart
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloorC3 W hW F s H hs
      hH hscale hchart
  obtain ⟨g, K, hg, hK, Nq, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion H lo Real.pi c A B
      hH hlo hc hA.le hB.le
  let small := min (g / 2) (g ^ 2 / 8)
  have hsmall : 0 < small := lt_min (by positivity) (by positivity)
  have hTend (m : ℝ) : Tendsto (fun β => m * δ β) atTop (𝓝 0) := by
    simpa only [mul_zero] using hδ.const_mul m
  let B₀ := Cdet * Real.exp 1
  have hB₀ : 0 < B₀ := by dsimp only [B₀]; positivity
  refine ⟨B₀⁻¹ * (g ^ 2 / 8), 4 * (B₀ * ((K + small) ^ 2 + small) + 1),
    by positivity, by positivity, ?_⟩
  filter_upwards [hread, (hTend Cr).eventually_le_const (by norm_num : (0 : ℝ) < 1),
    (hTend Cu).eventually_le_const hsmall] with β hread hr hu hb
  obtain ⟨N, hN⟩ := hread hb
  refine ⟨max N (max Nd Nq), ?_⟩
  intro ξ hx i M hReady P Dk Δ T hT hTg hSize Z bulk
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let pp := rgFourierProjection (M.chart.shell.p 0)
  let pm := rgFourierProjection (M.chart.shell.p 1)
  apply canonicalNormalizationAt_of_lastMode_and_deletedDeterminant (sl β) hb hx hT
    i.val.toLiquidHoneycombWeights Dk Δ 1 Cdet K small g
    hCdet hK hsmall.le hg (min_le_left _ _) (min_le_right _ _) (hrec β hb T hT hTg i)
  refine ⟨pp, pm, ?_⟩
  intro y hy
  obtain ⟨hZ, hz, hreadT⟩ := hN ξ hx i M hReady
  obtain ⟨S, _, hloStop, _, _, _, hq, data, hpp, hpm, hkp, hkm, up, um, v, hcorr, hact, _⟩ :=
    hreadT T hT ((le_max_left _ _).trans hSize) y hy
  have hp : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      pp (S.mode 0) := by
    rw [← (show data.plusZero = pp from hpp), ← hkp]
    exact data.plusMode_nearest
  have hm : IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      pm (S.mode 1) := by
    rw [← (show data.minusZero = pm from hpm), ← hkm]
    exact data.minusMode_nearest
  have hNd : Nd ≤ (T.scale : ℕ) := (le_max_left _ _).trans ((le_max_right _ _).trans hSize)
  have hNq : Nq ≤ (T.scale : ℕ) := (le_max_right _ _).trans ((le_max_right _ _).trans hSize)
  have hshapeT := hshape β hb T hT
  have hmono : Real.pi / (2 * H * (T.scale : ℝ)) ≤
      Real.pi / (2 * (sl β).shapeConstant * (T.scale : ℝ)) := by
    have h0 : 0 < (sl β).shapeConstant := (sl β).shapeConstant_pos
    have hT0 : (0 : ℝ) < T.scale := by exact_mod_cast T.scale.pos
    exact div_le_div_of_nonneg_left Real.pi_pos.le (mul_pos (mul_pos two_pos h0) hT0)
      (mul_le_mul_of_nonneg_right (by linarith only [hDle β hb]) hT0.le)
  have hDt := hdet i M.param T hshapeT hNd y (S.mode 0) (S.mode 1)
    (by simpa only [pp, M.centers_eq.1] using hp) (by simpa only [pm, M.centers_eq.2] using hm)
  have hdisp (ν : Fin 2) (q : ℝ × ℝ) :=
    (hgeometry i M.param M.chart M.coordinate_eq M.symbol_eq M.centers_eq).2.2 ν q
  have hrad : M.chart.shell.dStar.val ≤ Real.pi := by
    linarith only [M.chart.shell.chart_radius, M.chart.shell.dStar.property]
  have hbnd := hbare M.chart M.history hrad
    (fun ν q => ⟨(hdisp ν q).1, (hdisp ν q).2.1, (hdisp ν q).2.2.2.1⟩)
    hZ hz S hshapeT hNq hloStop
  have b₀ := hbnd 0 hp (hq 0).2
  have b₁ := hbnd 1 hm (hq 1).2
  let data' : WitnessLastModeZeroSource T y Dk Δ _ 1 :=
    ⟨data.plusZero, data.minusZero, data.zeros,
      data.plusMode, data.minusMode, data.plusMode_nearest, data.minusMode_nearest,
      data.modes_ne, data.prefactor, data.action, data.action_shape, by
        obtain ⟨phase, r, hphase, hlog, hEq⟩ := data.prefactor_formula
        exact ⟨phase, r, hphase, hlog.trans hr, hEq⟩, data.partition_formula⟩
  refine ⟨data', hpp, hpm, ?_, _, _, up, um, v, hact, b₀.1, b₁.1, hcorr.trans hu, ?_, ?_⟩
  · dsimp only [data']
    rw [hkp, hkm]
    exact hDt
  · intro hd
    have hd' : Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist (S.mode 0) pp := by
      simpa only [data', hkp] using hmono.trans hd
    simpa only [data', hkp] using b₀.2 hd'
  · intro hd
    have hd' : Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist (S.mode 1) pm := by
      simpa only [data', hkm] using hmono.trans hd
    simpa only [data', hkm] using b₁.2 hd'

set_option backward.isDefEq.respectTransparency false in
/-- Obtain the two canonical partition bounds on the same C.3 members. -/
theorem packet6MovingCanonicalNormalizationOn_of_framedSeedOnC3
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hDle : ∀ β, β ∈ (sl β).betaRange → (sl β).shapeConstant ≤ H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (Tgood : RGTorusShape → Prop)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (hrec : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, Tgood T → ∀ w : W,
      RgFourCharacterReconstruction T w.val.toLiquidHoneycombWeights)
    (B : LastModeSampledFrameCalculus H) (hFrame : B.SupportsC3 F s)
    (cut : W → TorusFirstStepCutoff)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) (hCuv : 0 ≤ Cuv)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (hmember : Packet6MovingMarkedSeedOnC3 sl H W F s cut B MP uvRate amplitude Cuv Ready) :
    ∃ cl cu : ℝ, 0 < cl ∧ 0 < cu ∧ ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        let Dk := rgDressedFourierDispersion ((F w).physicalSetup M.param)
        let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
          B.flow.ρ B.flow.cΓ M.ultravioletScalar
        ∀ (T : RGTorusShape) (hT : T ∈ (sl β).tori), Tgood T → N ≤ (T.scale : ℕ) →
          let Z := ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight ((sl β).torusCoefficient β ξ T hT)
              w.val.toLiquidHoneycombWeights P
          let bulk := rgDeletedDeterminantNormalization T Dk Δ
          cl * bulk ≤ Z ∧ Z ≤ cu * bulk := by
  have hlo := B.lo_pos
  have hStop := lastMode_sampledCompactStopAt_of_forwardBoundC3 W hW F s hscale hchart
    H B.lo hH hlo (fun w M hs hχ => (hFrame w M hs hχ).1)
  obtain ⟨Cr, Cu, hCr, hCu, hreadConvergence⟩ :=
    packet6_sampledStoppedReadoutsWithFrameOn_of_shells_and_memberCutoffAndUltravioletC3 sl H hH hshape
      W F s B.lo B.inverseBound B.planarGram B.ratioCap B.flow B.vacuum hlo B.inverseBound_ge_one
      B.planarGram_pos B.ratioCap_pos B.flowCalculus B.vacuumCalculus B.spatial_eq B.degree_le
      B.gram_eq hStop (fun w M hs hχ => (hFrame w M hs hχ).2) MP uvRate amplitude Cuv hRate hAmp
      hCuv Ready cut hmember
  have hread : ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M → LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ B.lo
          B.flow (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu :=
    hreadConvergence.mono fun β hb hβ => by
      obtain ⟨N, hN⟩ := hb hβ
      exact ⟨N, fun ξ hξ w M hReady => (hN ξ hξ w M hReady).1⟩
  obtain ⟨cl, cu, hcl, hcu, hnorm⟩ := packet6_canonicalNormalizationOn_of_stoppedReadoutsWithFrameC3
    sl H hH hDle hshape Tgood W hW F s.val B.lo s.property hlo (fun w => (hscale w).ge) hchart
    Ready B.flow (coefficientRgMovingScale MP.Cd MP.cd)
    (firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos) hrec Cr Cu hread
  exact ⟨cl, cu, hcl, hcu, hnorm⟩

end

end TiltedIsing.Impl.RG.Weak51
