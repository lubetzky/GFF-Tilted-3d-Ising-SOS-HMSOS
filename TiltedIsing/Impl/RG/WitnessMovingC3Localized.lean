-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WitnessMovingC3Normalization
public import TiltedIsing.Impl.RG.WitnessMovingTopLocalized
import TiltedIsing.Impl.RG.WitnessMovingC3Determinant
import TiltedIsing.Impl.RG.WitnessMovingC3ScaledWitness
import TiltedIsing.Impl.Transfer.HmsosWitnessTailVacuumDegree
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTrimmedStop
import TiltedIsing.Impl.RG.BulkFirstStepRates
import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve
import Mathlib.Tactic

/-! # Localized numerator and shared witness exponent on the C.3 profile -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology Dimers Grassmann Lozenge Transfer Packet3
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Transfer the shell budgets to the localized C.3 frame. -/
theorem witnessSampledFrameCalculus_with_localizedForcingC3 :
    ∃ b c cap : ℝ, 0 < b ∧ 0 < c ∧ 0 < cap ∧
      (∀ (P : JetFlowConstants), WitnessSampledLocalizedReserve b c P →
        ∀ sMin : ℝ, 0 < sMin →
          ∃ r C : ℝ, 0 < r ∧ r ≤ 1 / 32 ∧ 0 < C ∧
            WitnessSampledPhysicalForcingOnShellsAt P sMin r C) ∧
    ∀ {H : ℝ} (B : LastModeSampledFrameCalculus H), B.flow.κ ≤ cap →
      ∃ B' : LastModeSampledFrameCalculus H,
        B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧
        B'.flow.c₁ = B.flow.c₁ ∧ B'.flow.cΓ = B.flow.cΓ ∧
        WitnessSampledLocalizedReserve b c B'.flow ∧
        ∀ {W : Set NormalizedLiquidWeight} (F : W → DressedDispersionSourceExactZeroFamily)
          (s : {x : ℝ // 0 < x}), B.SupportsC3 F s → B'.SupportsC3 F s := by
  obtain ⟨b, c, cap, hb, hc, hcap, chooseFlow, forcing⟩ :=
    witnessSampledFramedForcing_of_localizedReserve
  obtain ⟨vacCap, hVacCap, chooseVac⟩ :=
    @jetFlow_choose_calculus_constants lastMode_commonF54SamplingKernel
  refine ⟨b, c, min cap vacCap, hb, hc, lt_min hcap hVacCap, forcing, ?_⟩
  intro H B hκ
  obtain ⟨P, hPκ, hP₁, hPΓ, hCalc, hReserve⟩ := chooseFlow ⟨B.flow.κ, B.flow.κ_pos⟩
    (hκ.trans (min_le_left _ _)) B.flow.c₁ B.flow.cΓ B.flow.c₁_pos B.flow.cΓ_pos
  let G := max B.vacuum.cΓ (((5 / 4 : ℝ) * P.ρ) ^ 2)
  have hG : 0 < G := B.vacuum.cΓ_pos.trans_le (le_max_left _ _)
  obtain ⟨V, hVκ, hV₁, hVΓ, hVac⟩ := chooseVac ⟨B.flow.κ, B.flow.κ_pos⟩
    (hκ.trans (min_le_right _ _)) B.vacuum.c₁ G B.vacuum.c₁_pos hG
  have hρ : (5 / 4 : ℝ) * P.ρ ≤ V.ρ := by
    have hVpos := zero_lt_one.trans_le V.rho_ge_one
    have hGram : 4 * Real.sqrt G ≤ 0.09 * V.ρ := by
      rw [← hVΓ]
      exact (div_le_iff₀ hVpos).mp (by simpa only [mul_div_assoc] using V.gram_reserve)
    have hsq : (5 / 4 : ℝ) * P.ρ ≤ Real.sqrt G := by
      rw [← Real.sqrt_sq (show 0 ≤ (5 / 4 : ℝ) * P.ρ by positivity [P.rho_ge_one])]
      exact Real.sqrt_le_sqrt (le_max_right _ _)
    exact hsq.trans (by linarith only [hGram, hVpos])
  let η := min B.ratioCap (min P.ε₀ V.ε₀)
  let B' : LastModeSampledFrameCalculus H :=
    { B with
      flow := P
      vacuum := V
      ratioCap := η
      ratioCap_pos := lt_min B.ratioCap_pos (lt_min P.epsilon_pos V.epsilon_pos)
      flowCalculus := hCalc
      vacuumCalculus := hVac
      spatial_eq := hVκ.trans hPκ.symm
      degree_le := hρ
      gram_eq := by rw [hPΓ, hP₁]; exact B.gram_eq }
  refine ⟨B', rfl, hPκ, hP₁, hPΓ, hReserve, ?_⟩
  intro W F s hB w M hs hχ
  obtain ⟨hForward, hShells⟩ := hB w M hs hχ
  refine ⟨hForward, ?_⟩
  intro hRatio
  obtain ⟨hInv, hBudget, hPlanar, hVacShell⟩ :=
    hShells (fun j => (hRatio j).trans (min_le_left _ _))
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let ζ (j : ℕ) := 1 + (R.z (j + 1) : ℂ)
  have hζ (j : ℕ) : ‖ζ j - 1‖ ≤ η := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hRatio j
  refine ⟨hInv, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · simpa only [B', hPκ, hP₁, hPΓ] using hBudget.1
  · intro j
    have hj : ‖ζ j - 1‖ ≤ P.ε₀ :=
      (hζ j).trans ((min_le_right _ _).trans (min_le_left _ _))
    exact ⟨hj, lastMode_sampledShell_degreeReserve_of_f54 P le_rfl (ζ j)
      (hj.trans (@JetFlowCalculusBounds.radius_le lastMode_commonF54SamplingKernel P hCalc))⟩
  · simpa only [B', hPκ, hP₁, hPΓ] using hBudget.2.2
  · simpa only [B', hPκ, hP₁] using hPlanar
  · intro j
    refine ⟨(hζ j).trans ((min_le_right _ _).trans (min_le_right _ _)), ?_⟩
    change SourceRGShellBounds M.chart j V.κ V.c₁ V.cΓ _
    rw [hVκ, hV₁]
    have hGram : B.vacuum.cΓ ≤ V.cΓ := hVΓ.symm ▸ le_max_left _ _
    apply lastMode_sourceShellBounds_raiseGram hGram
    simpa only [B.spatial_eq] using (hVacShell j).2

set_option backward.isDefEq.respectTransparency false in
/-- Obtain the moving member numerator on the same C.3 framed seed. -/
theorem packet6MovingMemberNumeratorOn_of_framedSeedOnC3
    (sl : ℝ → RGAdmissible (ℝ × ℝ)) (H : ℝ) (hH : 0 < H)
    (hshape : ∀ β, β ∈ (sl β).betaRange → ∀ T ∈ (sl β).tori, rgTorusShapeNorm T ≤ H)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart)
    (B : LastModeSampledFrameCalculus H)
    (r Cforce : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt B.flow s.val r Cforce)
    (cut : W → TorusFirstStepCutoff) (aQ cQ : ℝ)
    (hFrame : B.SupportsC3 F s)
    (hSpatial : B.flow.κ * Real.sqrt s.val ≤ aQ)
    (hDegree : 2 * (B.flow.ρ * Real.sqrt s.val) ≤ cQ)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) (hCuv : 0 ≤ Cuv)
    (Ready : ∀ (β : ℝ), β ∈ (sl β).betaRange → ∀ ξ : ℝ × ℝ, ξ ∈ (sl β).parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (hmember : Packet6MovingMarkedSeedOnC3 sl H W F s cut B MP uvRate amplitude Cuv Ready) :
    Packet6MovingMemberNumeratorOn sl W F cut B.flow aQ cQ Ready := by
  unfold Packet6MovingMarkedSeedOnC3 at hmember
  unfold Packet6MovingMemberNumeratorOn
  let C := B.flow
  let Cvac := B.vacuum
  let lo := B.lo
  have hlo := B.lo_pos
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨Iterm, slope, cTerm, εq, _, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    _, hK, stop⟩ := lastMode_sampledCompactStopAt_of_forwardBoundC3 W hW F s hscale hchart
      H lo hH hlo (fun w M hs hχ => (hFrame w M hs hχ).1)
  have hfloor (w : W) : s.val ≤ (F w).s₀.val := (hscale w).ge
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloorC3 W hW F s.val H s.property hH hfloor hchart
  obtain ⟨_, _, c, A₂, B₂, _, _, hc, hA₂, hB₂, hgeometry⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloorC3 W hW F s.val s.property hfloor hchart
  obtain ⟨_, Cbare, _, hBareBound, Nb, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion H lo s.val c A₂ B₂ hH hlo hc hA₂.le hB₂.le
  obtain ⟨εm, Cmark, hεm, hCmark, insert⟩ :=
    packet6_witnessMovingUnnormalizedInsertion_le_of_certifiedSeedAndTrims_uniform (Ξ := ℝ × ℝ) H hH MP lo (2 * lo) B.inverseBound Iterm
      B.planarGram slope cTerm hlo hhi B.inverseBound_ge_one B.planarGram_pos hslope.le hIterm.le
      hcTerm s.val s.val Cuv (K * MP.C) Cdet Cbare s.property s.property hCuv
      (mul_nonneg hK MP.C_pos.le) hCdet hBareBound C Cvac B.gram_eq B.flowCalculus
      B.vacuumCalculus B.spatial_eq B.degree_le r Cforce hr hForcing uvRate amplitude hRate hAmp
  refine ⟨Cmark, hCmark, ?_⟩
  let δ := coefficientRgMovingScale MP.Cd MP.cd
  let e := min (min 1 εm) (min ((min C.ε₀ Cvac.ε₀) / (2 * max 1 MP.C))
    (min (min B.ratioCap εq / MP.C) ((MP.C + 1)⁻¹)))
  have hB : 0 < 2 * max 1 MP.C :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  have he : 0 < e := lt_min (lt_min one_pos hεm)
    (lt_min (div_pos (lt_min C.epsilon_pos Cvac.epsilon_pos) hB)
      (lt_min (div_pos (lt_min B.ratioCap_pos hεq) MP.C_pos)
        (inv_pos.mpr (add_pos MP.C_pos one_pos))))
  have hδ := firstBulkRate_tendsto_zero MP.Cd MP.cd MP.cd_pos
  have hsmall := hδ.eventually_le_const he
  obtain ⟨Nlarge, hNlarge⟩ := exists_nat_gt (H ^ 2 / 4)
  filter_upwards [hmember, hsmall] with β hmem hsmall
  change δ β ≤ e at hsmall
  have hδpos : 0 < δ β := mul_pos MP.Cd_pos (Real.exp_pos _)
  have hδ₁ : δ β ≤ 1 := hsmall.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδε : δ β ≤ εm := hsmall.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsmallBoth : 2 * max 1 MP.C * δ β ≤ min C.ε₀ Cvac.ε₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hB).mp
      (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδsq : (δ β) ^ 2 ≤ δ β := by nlinarith only [hδ₁, hδpos.le, mul_nonneg hδpos.le (sub_nonneg.mpr hδ₁)]
  have hη : 0 ≤ MP.C * (δ β) ^ 2 := mul_nonneg MP.C_pos.le (sq_nonneg _)
  have hηsmall : MP.C * (δ β) ^ 2 ≤ min B.ratioCap εq := by
    have h := (le_div_iff₀ MP.C_pos).mp
      (hsmall.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
    exact (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le).trans (by simpa only [mul_comm] using h)
  have hηlt : MP.C * (δ β) ^ 2 < 1 := by
    linarith only [hηsmall.trans ((min_le_right _ _).trans hquarter)]
  intro hβ
  obtain ⟨Nu, hNu⟩ := hmem hβ
  refine ⟨max Nu (max Ns (max Nd (max Nb Nlarge))), ?_⟩
  intro ξ hξ w M hReady
  let D := M.chart
  let P := (F w).physicalSetup M.param
  obtain ⟨hscaleD, hchi, hcut, hw, hmu, hplateau, hReal, ⟨RQI, hPoint, hBall, hRad⟩,
    hh, huv⟩ := hNu ξ hξ w M hReady
  have hCert := hh
  obtain ⟨hStep, hLocal, hHistory, hRatio, limit, hFlow, hLimit⟩ := hh
  obtain ⟨hZ, hInvTerm, hSlope, _, _, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    (hFrame w M hscaleD hchi).2 (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  dsimp only
  intro T hT hN y hy
  have hShape := hshape β hβ T hT
  have hN' := (le_max_right Nu _).trans hN
  have hNdetTail := (le_max_right Ns _).trans hN'
  have hNtail := (le_max_right Nd _).trans hNdetTail
  have hSize : H ^ 2 / 4 ≤ (T.scale : ℝ) :=
    hNlarge.le.trans (Nat.cast_le.mpr ((le_max_right Nb _).trans hNtail))
  obtain ⟨S, hSame, hloS, hhiS, hNorm, hq, hp, hNear, hStop, _, hScale, _,
    hDen, hDenTerm, ω, hActive, hQuad⟩ :=
    stopAt T hShape ((le_max_left Ns _).trans hN') y
  have hFast : sourceFastSetup S.family S.member = P :=
    congrArg (fun x : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup x.1 x.2) hSame
  have hCenter (ν : Fin 2) : D.shell.p ν = physicalDispersionPointCoordinates P ν := by
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  obtain ⟨hTrim, hTrimVac, hPhase, hVfin, Xuv, hSum, hUVscalar,
    hErr, hBalanced, hSeed⟩ :=
    huv T hT ((le_max_left _ _).trans hN) y hy S hSame
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm,
      inv_one, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hFactor (b : ℝ) (hb : 0 ≤ b) : b * (MP.C * (δ β) ^ 2) ≤ (b * MP.C) * δ β := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδsq MP.C_pos.le) hb
  let out := torusFirstStepImageSiteEquiv T
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let site := (Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)).symm
  have hDsp := hdet w M.param T hShape ((le_max_left Nd _).trans hNdetTail) y
    (S.mode 0) (S.mode 1)
    (by rw [← M.centers_eq.1]; exact hNear 0)
    (by rw [← M.centers_eq.2]; exact hNear 1)
  have hGeom (ν : Fin 2) (q : ℝ × ℝ) :=
    (hgeometry w M.param D M.coordinate_eq M.symbol_eq M.centers_eq).2.2 ν q
  have hBare (ν : Fin 2) := (hbare D M.history hscaleD.le
    (fun ν q => ⟨(hGeom ν q).1, (hGeom ν q).2.1, (hGeom ν q).2.2.2.1⟩)
    hZ hz S hShape ((le_max_left Nb _).trans hNtail) hloS ν (hNear ν) (hNorm ν).2).1
  have hSpatialD : C.κ * Real.sqrt D.shell.dStar.val ≤ aQ := hscaleD.symm ▸ hSpatial
  have hDegreeD : 2 * (C.ρ * Real.sqrt D.shell.dStar.val) ≤ cQ := hscaleD.symm ▸ hDegree
  have hMin : s.val ≤ D.shell.dStar.val := hscaleD.ge
  have hMax : D.shell.dStar.val ≤ s.val := hscaleD.le
  have hRead (q₀ : ℝ) :=
    insert (sl β) (hshape β hβ) β hβ ξ hξ D M.interaction M.history hCert hMin hMax hBudget hStep hReal hHistory hSlope hRatio hδ₁
    hδε hηlt hsmallBoth limit hFlow hLimit
    (fun j => (hShellVac j).2) hTrim hTrimVac T hT hSize y hy S (cut w)
    out grid site ω hloS hhiS (by rw [hFast]; exact hplateau) (by rw [hFast]; exact hCenter)
    (hcut.trans (congrArg physicalDispersionAdaptedCutoff hFast.symm))
    (M.symbol_eq.trans (congrArg physicalDressedDispersion hFast.symm))
    hActive hp hNear hq hStop hZ hScale hDen hDenTerm
    (by rw [hFast]; exact hDsp.1) (by rw [hFast]; exact hDsp.2) hSum hτ
    RQI Xuv hPoint hBall hRad hLocal hPhase hVfin hErr hBalanced hSeed hInv hShell hInvTerm
    M.ultravioletScalar hUVscalar (hQuad.trans (hFactor K hK)) hBare (aQ := aQ) (cQ := cQ) (q₀ := q₀)
  refine ⟨S, hSame, fun x q Q hQ => ?_⟩
  have hBound := hRead q hSpatialD hDegreeD x Q hQ
  rw [hFast] at hBound
  exact hBound

set_option backward.isDefEq.respectTransparency false in
/-- Read the localized numerator with the original frame scalar. -/
theorem packet6MovingMemberNumeratorOn_of_localizedFrameSeedOn_plusC3 :
    ∃ κMax > 0,
    ∀ (F : TemperatureIndexedFamily (ℝ × ℝ)) (hH : 0 < F.shapeConstant)
      (B : LastModeSampledFrameCalculus F.shapeConstant), B.flow.κ ≤ κMax →
    ∃ B' : LastModeSampledFrameCalculus F.shapeConstant,
      B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧ B'.flow.cΓ = B.flow.cΓ ∧
    (∀ {W' : Set NormalizedLiquidWeight} (E' : W' → DressedDispersionSourceExactZeroFamily)
      (s' : {x : ℝ // 0 < x}), B.SupportsC3 E' s' → B'.SupportsC3 E' s') ∧
    ∀ (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
      (E : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x}),
    (∀ w, (E w).s₀.val = s.val) →
    (∀ w, (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) →
    ∀ (cut : W → TorusFirstStepCutoff) (aQ cQ : ℝ),
    B.SupportsC3 E s →
    B'.flow.κ * Real.sqrt s.val ≤ aQ →
    2 * (B'.flow.ρ * Real.sqrt s.val) ≤ cQ →
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
      0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
    ∀ (Ready : ∀ (β : ℝ), β ∈ (F.slice β).betaRange → ∀ ξ : ℝ × ℝ,
      ξ ∈ (F.slice β).parameterRange → ∀ w : W, LastModeSampledNormalizationMember (E w) → Prop),
    Packet6MovingMarkedSeedOnC3 F.slice F.shapeConstant W E s cut B' MP uvRate amplitude Cuv Ready →
    Packet6MovingMemberNumeratorOn F.slice W E cut B.flow aQ cQ Ready := by
  obtain ⟨_, _, κMax, _, _, hκMax, forcing, prepare⟩ := witnessSampledFrameCalculus_with_localizedForcingC3
  refine ⟨κMax, hκMax, ?_⟩
  intro F hH B hκ
  obtain ⟨B', hlo, hBκ, _, hGram, hReserve, supports⟩ := prepare B hκ
  refine ⟨B', hlo, hBκ, hGram, fun E' s' h => supports E' s' h, ?_⟩
  intro W hW E s hscale hchart cut aQ cQ hB hSpatial hDegree MP uvRate amplitude Cuv hRate hAmp hCuv
    Ready hSeed
  obtain ⟨r, Cforce, hr, _, _, hForcing⟩ := forcing B'.flow hReserve s.val s.property
  have hshape : ∀ β, β ∈ (F.slice β).betaRange → ∀ T ∈ (F.slice β).tori,
      rgTorusShapeNorm T ≤ F.shapeConstant := fun β hβ T hT =>
    ((F.slice β).bounded_shape T hT).trans (F.shapeConstant_bound β hβ)
  obtain ⟨C, hC, hNum⟩ := packet6MovingMemberNumeratorOn_of_framedSeedOnC3 F.slice F.shapeConstant hH
    hshape W hW E s hscale hchart B' r Cforce hr hForcing cut aQ cQ (supports E s hB) hSpatial
    hDegree MP uvRate amplitude Cuv hRate hAmp hCuv Ready hSeed
  refine ⟨C, hC, hNum.mono fun β hβ hb => ?_⟩
  obtain ⟨N, hN⟩ := hβ hb
  refine ⟨N, fun ξ hξ w M hReady => ?_⟩
  have hScalar : lastMode_sampledBulkScalar M.chart M.interaction M.history
      B'.flow.ρ B'.flow.cΓ M.ultravioletScalar =
      lastMode_sampledBulkScalar M.chart M.interaction M.history
        B.flow.ρ B.flow.cΓ M.ultravioletScalar := by
    rw [hGram]
    exact lastMode_sampledBulkScalar_eq_of_degree _ _ _
      (zero_lt_one.trans_le B'.flow.rho_ge_one) (zero_lt_one.trans_le B.flow.rho_ge_one) _ _
  have hRead := hN ξ hξ w M hReady
  dsimp only at hRead ⊢
  rwa [hScalar] at hRead

set_option backward.isDefEq.respectTransparency false in
/-- Use the same exponent for the C.3 numerator and moving witness. -/
theorem packet6_cardAndWitness_sharedExponent_of_localizedSeed_plusC3
    [LinearOrder FieldOccurrence]
    (F : Family) (m : CoefficientRgMarkedEnvelopeFamily F.D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (c : ℝ) (hc : 0 < c) (γ row : ℝ) (hγ : 0 < γ) (hrow : 0 < row) :
    ∃ capW > 0, ∃ κ₀ > 0,
    ∀ (B : LastModeSampledFrameCalculus (max 1 F.D.shapeConstant)), B.flow.κ ≤ κ₀ →
    ∃ B' : LastModeSampledFrameCalculus (max 1 F.D.shapeConstant),
      B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧ B'.flow.cΓ = B.flow.cΓ ∧
    (∀ {W' : Set NormalizedLiquidWeight} (E' : W' → DressedDispersionSourceExactZeroFamily)
      (s' : {x : ℝ // 0 < x}), B.SupportsC3 E' s' → B'.SupportsC3 E' s') ∧
    ∀ (d : ℝ) (hd : 0 < d), d ≤ capW →
    ∀ (s : {x : ℝ // 0 < x}) (E : K → DressedDispersionSourceExactZeroFamily),
      s.val ≤ 1 → γ * s.val ≤ d →
      (∀ w, (E w).s₀.val = s.val) →
      (∀ w, (E w).source.chart = (kasteleynDressedDispersionSourceDataC3 w.val.toLiquidHoneycombWeights).chart) →
      (∀ w, firstStepFamilyMovingSupportConstant (E w).source * s.val ≤ d) →
      ∀ Mrow : ℝ, 0 < Mrow →
      (∀ (w : K) (z : DressedSourceParameter (E w).toFast.toSmall.s₀.1 (E w).toFast.toSmall.bStar),
        Summable (fun x => firstIntegrationSpatialWeight (row * Real.sqrt s.val) x *
          ‖dressedSourceFastSpatialMatrixElement (E w).toFast z x‖) ∧
        firstStepPlanarWeightedNorm (row * Real.sqrt s.val)
          (dressedSourceFastSpatialMatrixElement (E w).toFast z) ≤ Mrow) →
      B.SupportsC3 E s →
      2 * (B'.flow.ρ * Real.sqrt s.val) ≤ c →
      ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
        0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
      ∀ (Ready : ∀ (β : ℝ), β ∈ (F.D.slice β).betaRange → ∀ ξ : ℝ × ℝ,
        ξ ∈ (F.D.slice β).parameterRange → ∀ w : K, LastModeSampledNormalizationMember (E w) → Prop),
      Packet6MovingMarkedSeedOnC3 F.D.slice (max 1 F.D.shapeConstant) K E s
        (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
        B' MP uvRate amplitude Cuv Ready →
      ∀ (z : ℝ → F.K → (w : K) → DressedSourceParameter ((E w).toFast).s₀.val ((E w).toFast).bStar)
        (Δ : RgBulkScalarFamily (ℝ × ℝ)),
      (∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.D.slice β).betaRange, ∀ (ξ : F.K)
        (hξ : ξ.val ∈ (F.D.slice β).parameterRange) (w : K),
        ∃ M : LastModeSampledNormalizationMember (E w), Ready β hβ ξ.val hξ w M ∧
          M.param = z β ξ w ∧
          Δ β ξ.val w.val.toLiquidHoneycombWeights =
            lastMode_sampledBulkScalar M.chart M.interaction M.history B.flow.ρ B.flow.cΓ
              M.ultravioletScalar) →
      ∃ a C rate : ℝ, 0 < a ∧ 0 < C ∧ 0 < rate ∧
        Packet6OneInsertionMovingRgBoundPremiseOnSlopes F K (fun w => (E w).toFast)
          (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
          z Δ a c ∧
        ∀ᶠ β : ℝ in atTop, let D := F.D.slice β
          ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
            ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ D.parameterRange) (w : K)
              (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
              GeneralFamilyMovingWitnessAt F m β hβ ξ hξ T hT w.val.toLiquidHoneycombWeights
                (generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights)
                (E w).toFast a c C rate := by
  obtain ⟨capW, hcapW, κMark, hκMark, hT2⟩ :=
    generalFamilyIndexedMovingWitness_scaled_of_externalInputsC3 F K hK hexistence hparity c hc γ row
      hγ hrow
  obtain ⟨κMax, hκMax, hloc⟩ := packet6MovingMemberNumeratorOn_of_localizedFrameSeedOn_plusC3
  refine ⟨capW, hcapW, min κMark κMax, lt_min hκMark hκMax, ?_⟩
  intro B hBκ
  obtain ⟨B', hlo, hBκ', hcΓ, hsup, hB'⟩ := hloc (packet6FamilyMaxShape F.D)
    (lt_max_of_lt_left one_pos) B (hBκ.trans (min_le_right _ _))
  refine ⟨B', hlo, hBκ', hcΓ, hsup, ?_⟩
  intro d hd hdcap s E hs1 hγd hscale hchart hsupport Mrow hMrow hrows hSupports hdeg MP uvRate
    amplitude Cuv hRate hAmp hCuv Ready hSeed z Δ hsel
  have hscale' : ∀ w, (E w).toFast.s₀ = s := fun w => Subtype.ext (hscale w)
  obtain ⟨a, C, rate, κMax', ρMax, ha, hκa, hC, hrate, _, _, _, hwit⟩ :=
    hT2 d hd hdcap s (fun w => (E w).toFast) hs1 hγd hchart hscale' hsupport Mrow hMrow hrows m
  have hκs : B'.flow.κ * Real.sqrt s.val ≤ a := by
    rw [hBκ']
    exact (mul_le_mul_of_nonneg_right (hBκ.trans (min_le_left _ _)) (Real.sqrt_nonneg _)).trans hκa
  have hnum := hB' K hK E s hscale hchart
    (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) a c
    hSupports hκs hdeg MP uvRate amplitude Cuv hRate hAmp hCuv Ready hSeed
  exact ⟨a, C, rate, ha, hC, hrate,
    packet6OneInsertionMovingRgBoundPremiseOnSlopes_of_memberNumerator F K E
      (fun w => generalFamilyPressureCutoff c d hc hd w.val.toLiquidHoneycombWeights) B.flow a c
      Ready z Δ hnum hsel, hwit⟩

end

end TiltedIsing.Impl.RG.Weak51
