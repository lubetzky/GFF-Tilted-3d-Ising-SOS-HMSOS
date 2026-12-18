-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingNormZeroSource
public import TiltedIsing.Impl.RG.WitnessMovingProducerFramed
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalFrame
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTrimmedStop
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The framed stopped readouts on the diagonal slices

`lastMode_sampledStoppedReadoutsWithFrameFor_of_shells_and_memberCutoffAndUltraviolet`
(`TiltedIsing/Impl/Transfer/LastModeF54SampledCanonicalFrame.lean`) concludes the framed stopped
readouts for ONE slice `A`. It uses `A` only through `A.shapeConstant`, the shape bound on its tori,
and the slice of the Berezin integral. The theorem below is the same estimate slice by slice, with a
number `H` and the uniform zero-source readout of `WitnessMovingNormZeroSource`; the
slice-by-slice seed hypothesis is the diagonal one.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Use one stopping interval and the same flow and vacuum calculi in
the ultraviolet input and the framed readout (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem packet6_sampledStoppedReadoutsWithFrameOn_of_shells_and_memberCutoffAndUltraviolet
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
    (hStop : LastModeSampledCompactStopAt F s H lo)
    (shells : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = honeycombShellCutoff →
      LastModeSampledFrameShellsAt M H lo I cPlanar εs C Cvac) :
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
      (_hRate : 0 < uvRate) (_hAmp : 0 ≤ amplitude) (_hCuv : 0 ≤ Cuv)
      (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
        ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    (∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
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
      ∀ T (hT : T ∈ (sl β).tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
        ∀ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
            DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ →
          LastModeSampledUltravioletReadout hT β ξ S cut M MP C Cvac uvRate amplitude Cuv) →
    ∃ Cr Cu : ℝ, 0 ≤ Cr ∧ 0 ≤ Cu ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (sl β).betaRange), ∃ N₀ : ℕ,
        ∀ ξ (hξ : ξ ∈ (sl β).parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
          Ready β hβ ξ hξ w M →
          LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C
            (coefficientRgMovingScale MP.Cd MP.cd β) Cr Cu := by
  obtain ⟨Iterm, slope, cTerm, εq, K₂, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := hStop
  intro MP uvRate amplitude Cuv hRate hAmp hCuv Ready hmember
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
  obtain ⟨cut, hscaleD, hchi, hcut, hw, hmu, hplateau, hReal, ⟨RQI, hPoint, hBall, hRad⟩,
    hh, huv⟩ := hNu ξ hξ w M hReady
  obtain ⟨hStep, hLocal, hHistory, hRatio, limit, hFlow, hLimit⟩ := hh
  obtain ⟨hZ, hInvTerm, hSlope, hDensity, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    shells w M hscaleD hchi (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  refine ⟨hZ, hz, ?_⟩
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

end

end TiltedIsing.Impl.RG.Weak51

