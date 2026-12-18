-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactStop
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactShells
public import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import Mathlib.Tactic

/-! # From the sampled member's signed seed to canonical normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- The forward equation of the realized sampled history in half-chart
units, with the initial local readout of the same compensated interaction. -/
@[expose] def LastModeSampledTunedHistoryAt
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p) (Hflow : SourceCriticalHistory)
    (MP : CoefficientRgMatchedFlowParameters) (β : ℝ) : Prop :=
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    let ζ j := 1 + (R.z (j + 1) : ℂ)
    let P := sourceCriticalPrescribedHistory Hflow ζ
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    let history := criticalOuterHistory P
    (letI := jetF54SamplingKernel D
     let output j := ((sourceRGIntegration D g).flowOutput D.shell history V j).localReadout
       (infraredScale Dh.shell (j + 1))
     SourceCriticalForwardStep (fun _ j =>
       ⟨fun w => (output j).nu w - 2 * (P.localCoefficients j).nu w,
         fun w i => (output j).slope w i - (P.localCoefficients j).slope w i -
           (R.z (j + 1) : ℂ) * linearDispersion Dh.shell w (jetMomentumBasis i) / ζ j,
         (output j).quartic - (P.localCoefficients j).quartic⟩) Hflow) ∧
    V.localReadout (infraredScale Dh.shell 0) = P.localCoefficients 0 ∧
    SourceCriticalHistoryReal Hflow ∧
    (∀ j, |R.z (j + 1)| ≤ MP.C * δ ^ 2) ∧
    ∃ quarticLimit : ℝ,
      (∀ j, criticalFlowQuadraticCoefficientNorm (Hflow.q j) +
        |Hflow.lambda (j + 1) - Hflow.lambda j| + |Hflow.lambda j - quarticLimit| ≤
          MP.C * δ * (((2 : ℝ) ^ (-MP.rDecay)) ^ j)) ∧ |quarticLimit| ≤ MP.C * δ

/-- Read the sampled forward history on the normalization member's chart
and initial interaction. -/
@[expose] def LastModeSampledTunedHistory
    {F : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember F)
    (MP : CoefficientRgMatchedFlowParameters) (β : ℝ) : Prop :=
  LastModeSampledTunedHistoryAt M.chart M.interaction M.history MP β

set_option backward.isDefEq.respectTransparency false in
/-- The ultraviolet seed in the physical signed grid, at the member's
compensated interaction and planar vacuum. The seed includes both trims
and applies before the nearest modes are discarded. -/
@[expose] def LastModeSampledUltravioletReadout
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (hT : T ∈ F.tori) (β : ℝ) (ξ : Ξ)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff)
    {E : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember E)
    (MP : CoefficientRgMatchedFlowParameters) (C Cvac : JetFlowConstants)
    (uvRate amplitude Cuv : ℝ) : Prop :=
    let D := M.chart
    let V := M.interaction
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt C.κ C.ρ
      (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt Cvac.κ Cvac.ρ
      (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * Cvac.cS * δ) ∧
    let out := torusFirstStepImageSiteEquiv T
    let grid := (Fintype.equivFin (FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))).symm
    let setup := sourceFastSetup S.family S.member
    let summableLog := ∀ U, Summable (fun j => ‖(monomialBasis _).coord U
      (S.ultravioletSiteLog β ξ hT cut MP.c.val out j)‖)
    let W := ∑' j, S.ultravioletSiteLog β ξ hT cut MP.c.val out j
    let C₀ := grassmannScalarPart _ W
    let φ := lastModeSpatialGridMap y (MP.c.val / Real.sqrt cut.cutoff.d.1)
      (MP.c.val * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
    let jet i := witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
    let signedLog : Algebra (Fintype.card (FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))) :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap _).comp φ) (W - C₀ • 1) +
      bilinearForm _ (Matrix.diagonal jet)
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let s j := infraredScale D.shell j
    let κ := C.κ / 2
    let hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
    let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)

    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
      (if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
        else τ (infraredLabelFlavor (α j.succ).1)).compAddMonoidHom Γ.subtype
    ∃ (hphase : ∀ n α j γ, ‖phase n α j γ‖ = 1) (hVfin : V.FiniteAt κ C.ρ (s 0))
      (Xuv : FiniteVolumeJetChart Γ),
    let raw := V.periodizedChart Γ phase hphase κ C.ρ (s 0)
      (half_pos C.κ_pos).le hρ (hs 0) hVfin
    summableLog ∧
    ‖C₀ - (rgTorusVolume T : ℂ) * M.ultravioletScalar‖ ≤ Cuv * δ ∧
    ‖Xuv - raw‖ ≤ amplitude * δ * Real.exp (-uvRate * Real.sqrt (T.scale * s 0)) ∧
    let q i := finiteVolumeBBFGridMomentum Γ τ (grid i)
    let active j := Finset.univ.filter (fun i : Fin _ => adaptedInfraredCutoff D j (q i) ≠ 0)
    let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (active j))
    let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
    WitnessGridChartBalanced Xuv ∧
    project 0 (NormedSpace.exp signedLog) = project 0 (IsNilpotent.exp (read 0 Xuv))

set_option backward.isDefEq.respectTransparency false in
/-- With the compact chart and shell calculus fixed, each realized
member can carry its own physical exterior cutoff. It is selected
before the torus and twist, and the readout constants and size cutoff
are still uniform over the members (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_sampledStoppedReadoutsFor_of_memberCutoffAndUltraviolet
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (κMax : ℝ) (hκMax : 0 < κMax) :
    ∃ (lo : ℝ) (C Cvac : JetFlowConstants), 0 < lo ∧ C.κ ≤ κMax ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M →
      let D := M.chart
      let P := (F w).physicalSetup M.param
      ∃ cut : TorusFirstStepCutoff, D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      cut.cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol cut.cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal cut.cutoff.weights cut.profile.toFun
          (2 * cut.cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S cut M MP C Cvac uvRate amplitude Cuv) →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  let H := A.shapeConstant
  have hH : 0 < H := A.shapeConstant_pos
  obtain ⟨lo, Iterm, slope, cTerm, εq, K₂, K, Ns, hlo, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := lastMode_sampledCompactStop_of_memberChart W hW F s hscale hchart H hH
  obtain ⟨I, cPlanar, εs, C, Cvac, hI, hcPlanar, hεs, _, hcalc, hGram, hκMax', hκ, _, hρ,
    hcalcVac, shells⟩ :=
    lastMode_sampledCompactF54Budget_of_scaleFloor W hW F s.val H lo κMax
      s.property hH hlo hκMax (fun w => (hscale w).ge) hchart
  refine ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, ?_⟩
  intro MP uvRate amplitude Cuv hRate hAmp hCuv Ready hmember
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨ε, Cv, Cbulk, Ct, hε, hCv, _, hCt, readout⟩ :=
    lastMode_sampledZeroSource_of_memberSeedAndQuadrature A MP lo (2 * lo) I Iterm cPlanar slope cTerm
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
  obtain ⟨cut, hscaleD, hchi, hcut, hw, hmu, hplateau, hReal, ⟨RQI, hPoint, hBall, hRad⟩,
    hh, huv⟩ := hNu ξ hξ w M hReady
  obtain ⟨hStep, hLocal, hHistory, hRatio, limit, hFlow, hLimit⟩ := hh
  obtain ⟨hZ, hInvTerm, hSlope, hDensity, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, _, hBudget, hShell, hShellVac⟩ := shells w M.param D
    M.coordinate_eq M.symbol_eq M.centers_eq hchi (hscaleD.trans (hscale w).symm)
    M.history (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  refine ⟨hZ, hz, ?_⟩
  intro T hT hN y hy
  have hShape := A.bounded_shape T hT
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
  obtain ⟨hTrim, hTrimVac, hPhase, hVfin, Xuv, hSum, hUVscalar, hErr, hBalanced, hSeed⟩ :=
    huv T hT ((le_max_left _ _).trans hN) y hy S hSame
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
  obtain ⟨_, result⟩ := readout β hβ ξ hξ D M.interaction M.history
    hBudget hStep hReal hHistory hSlope hRatio hδ₁ hδε hηlt hsmallBoth limit hFlow hLimit
    (fun j => (hShellVac j).2) hTrim hTrimVac T hT hSize y hy S cut out grid site ω
    hloS hhiS (by rw [hFast]; exact hplateau) (by rw [hFast]; exact hCenter)
    (hcut.trans (congrArg physicalDispersionAdaptedCutoff hFast.symm))
    (M.symbol_eq.trans (congrArg physicalDressedDispersion hFast.symm)) hActive hp hNear hq hStop
    hZ hScale hz hDen hDenTerm (by rw [hFast]; exact hDet) (hFast ▸ hmu)
    (by rw [hFast]; exact hZeros) hDistinct hSum hθ hτ RQI Xuv hPoint hBall hRad hLocal
    hPhase hVfin hErr hBalanced hSeed hInv hShell hInvTerm M.ultravioletScalar Cuv
    (K * MP.C) (K₂ * MP.C) (hDensity.trans (hFactor K₂ hK₂)) hUVscalar
    (hQuad.trans (hFactor K hK))
  obtain ⟨data, hplus, hminus, hmode₀, hmode₁, up, um, v, hAct, hAct_eq, hFourier⟩ := result
  refine ⟨S, hloS, hNorm, ⟨data.plusZero, data.minusZero, ?_, data.plusMode, data.minusMode,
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
/-- Derive the stopped readouts from the tuned sampled member and its
signed ultraviolet data. The shell and Gram budgets, stopping window,
quadratic density and error, and terminal bounds all use compact
constants chosen before the member and torus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledStoppedReadoutsFor_of_memberAndUltraviolet
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (κMax : ℝ) (hκMax : 0 < κMax) :
    ∃ (lo : ℝ) (C Cvac : JetFlowConstants), 0 < lo ∧ C.κ ≤ κMax ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (cut : W → TorusFirstStepCutoff)
      (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M →
      let D := M.chart
      let P := (F w).physicalSetup M.param
      D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol (cut w).cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S (cut w) M MP C Cvac uvRate amplitude Cuv) →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadoutsFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  obtain ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, read⟩ :=
    lastMode_sampledStoppedReadoutsFor_of_memberCutoffAndUltraviolet
      A W hW F s hscale hchart κMax hκMax
  refine ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, ?_⟩
  intro MP uvRate amplitude Cuv hRate hAmp hCuv cut Ready hmember
  apply read MP uvRate amplitude Cuv hRate hAmp hCuv Ready
  filter_upwards [hmember] with β hmember
  intro hβ
  obtain ⟨N, hN⟩ := hmember hβ
  exact ⟨N, fun ξ hξ w M hM => ⟨cut w, hN ξ hξ w M hM⟩⟩

/-- Specialize the common stopped estimate to one member per weight
and temperature. -/
theorem lastMode_sampledStoppedReadouts_of_memberAndUltraviolet
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (κMax : ℝ) (hκMax : 0 < κMax) :
    ∃ (lo : ℝ) (C Cvac : JetFlowConstants), 0 < lo ∧ C.κ ≤ κMax ∧
      Cvac.κ = C.κ ∧ (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C ∧
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (cut : W → TorusFirstStepCutoff)
      (member : ∀ β : ℝ, β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w)),
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W),
      let M := member β hβ ξ hξ w
      let D := M.chart
      let P := (F w).physicalSetup M.param
      D.shell.dStar.val = s.val ∧ D.shell.chi = honeycombShellCutoff ∧
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff P ∧
      (cut w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      P.mu = kasteleynSymbol (cut w).cutoff.weights ∧
      (∀ k, physicalDispersionCutoff P k ≠ 0 →
        firstStepFamilyPeriodicExternal (cut w).cutoff.weights (cut w).profile.toFun
          (2 * (cut w).cutoff.d.val) k = 1) ∧
      M.interaction.PhysicalReal ∧
      (∃ RQI : RenormalizedQuasiparticleInteraction,
        RQI.fermiPoint = D.shell.p ∧
        (∀ q, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell 0 → momentumNorm q ≤ RQI.radius) ∧
        RQI.radius ≤ jetEnlargedSamplingRadius D 0) ∧
      LastModeSampledTunedHistory M MP β ∧
      ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S (cut w) M MP C Cvac uvRate amplitude Cuv) →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      LastModeSampledStoppedReadouts A W F lo member C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  obtain ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, read⟩ :=
    lastMode_sampledStoppedReadoutsFor_of_memberAndUltraviolet A W hW F s hscale hchart κMax hκMax
  refine ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, ?_⟩
  intro MP uvRate amplitude Cuv hRate hAmp hCuv cut member hmember
  let Ready β hβ ξ hξ w M := M = member β hβ ξ hξ w
  obtain ⟨Cr, Cu, hCr, hCu, h⟩ := read MP uvRate amplitude Cuv hRate hAmp hCuv cut Ready (by
    filter_upwards [hmember] with β hmember
    intro hβ
    obtain ⟨N, hN⟩ := hmember hβ
    refine ⟨N, fun ξ hξ w M hM => ?_⟩
    change M = member β hβ ξ hξ w at hM
    subst M
    exact hN ξ hξ w)
  exact ⟨Cr, Cu, hCr, hCu, h.select member (Eventually.of_forall fun _ _ _ _ _ => rfl)⟩

end TiltedIsing.Impl.Transfer
