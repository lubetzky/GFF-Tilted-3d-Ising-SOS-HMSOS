-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledFramedForcing
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
import TiltedIsing.Impl.Transfer.HmsosWitnessTailVacuumDegree
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
import TiltedIsing.Impl.Transfer.WitnessEndpointSampledTrimmedStop
public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledPhysicalCoefficient
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # The marked numerator at a fixed physical sampled frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- The signed ultraviolet seed and causal sampled flow of each admitted
member at the stipulated cutoff. The common torus cutoff precedes the
member and the sign character (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.46 [`prop:witness-first-integration`]). -/
@[expose] def WitnessSampledMarkedSeedFor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (cut : W → TorusFirstStepCutoff) (B : LastModeSampledFrameCalculus A.shapeConstant)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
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
          LastModeSampledUltravioletReadout hT β ξ S (cut w) M MP B.flow B.vacuum uvRate amplitude Cuv

/-- The physical marked coefficient at each admitted member's bulk
normalization (the proof of Lemma 5.47 [`lem:one-insertion-rg`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
@[expose] def WitnessSampledMarkedNumeratorFor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds A)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (P : JetFlowConstants)
    (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        let D := rgDressedFourierDispersion ((F w).physicalSetup M.param)
        let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
          P.ρ P.cΓ M.ultravioletScalar
        ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (l : ℕ) (hl : 1 ≤ l),
            ‖witnessInsertionBerezin A marked β hβ ξ hξ T hT x l hl w.val.toLiquidHoneycombWeights y‖ ≤
              C * Real.exp (-c * max (l : ℝ) (A.fatSize β)) *
                rgDeletedDeterminantNormalization T D Δ

/-- The arbitrary balanced-insertion estimate of Lemma 5.47 [`lem:one-insertion-rg`] on a
realized sampled frame. The chosen last-mode coordinates are those of the
member, and the common constant and size cutoff precede the twist, anchor,
insertion and bound on its anchored norm. -/
@[expose] def WitnessSampledInsertionNumeratorFor
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (cut : W → TorusFirstStepCutoff) (P : JetFlowConstants) (a c : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ A.betaRange), ∃ N : ℕ,
      ∀ ξ (hξ : ξ ∈ A.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
        Ready β hβ ξ hξ w M →
        let D := rgDressedFourierDispersion ((F w).physicalSetup M.param)
        let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history
          P.ρ P.cΓ M.ultravioletScalar
        ∀ T (hT : T ∈ A.tori), N ≤ T.scale → ∀ y, IsUnitTwist y →
          ∃ S : LastModeMovingCoordinates T y,
            (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
              DressedSourceParameter G.s₀.val G.bStar) = ⟨(F w).toFast, M.param⟩ ∧
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (q : ℝ)
              (Q : WitnessMovingRetainedAlgebra T y S.family S.member),
              HasBalancedMovingInsertionRepresentative (cut w) y S.family S.member a c x Q q →
                ‖witnessMovingUnnormalizedInsertion A β ξ T hT (cut w).cutoff.weights y
                  S.family S.member Q‖ ≤ C * q * rgDeletedDeterminantNormalization T D Δ

set_option backward.isDefEq.respectTransparency false in
/-- Statement, Lemma 5.47 [`lem:one-insertion-rg`]. Fix the compensated first step,
its causal member data, and the localized forcing on the chosen frame.
The physical anchored norm uses reserves for localization and field degree.
The estimate applies to every balanced insertion, with a common constant
and a cutoff chosen before its support, norm bound and twist. The dispersion
and bulk scalar are those of the unmarked member. -/
theorem witnessSampledInsertionNumeratorFor_of_framedSeed
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (B : LastModeSampledFrameCalculus A.shapeConstant)
    (r Cforce : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt B.flow s.val r Cforce)
    (cut : W → TorusFirstStepCutoff) (aQ cQ : ℝ)
    (hFrame : B.Supports F s)
    (hSpatial : B.flow.κ * Real.sqrt s.val ≤ aQ)
    (hDegree : 2 * (B.flow.ρ * Real.sqrt s.val) ≤ cQ)
    (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ)
    (hRate : 0 < uvRate) (hAmp : 0 ≤ amplitude) (hCuv : 0 ≤ Cuv)
    (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (hmember : WitnessSampledMarkedSeedFor A W F s cut B MP uvRate amplitude Cuv Ready) :
    WitnessSampledInsertionNumeratorFor A W F cut B.flow aQ cQ Ready := by
  unfold WitnessSampledMarkedSeedFor at hmember
  unfold WitnessSampledInsertionNumeratorFor
  let H := A.shapeConstant
  let C := B.flow
  let Cvac := B.vacuum
  let lo := B.lo
  have hlo := B.lo_pos
  have hH := A.shapeConstant_pos
  have hhi : 0 ≤ 2 * lo := by positivity
  obtain ⟨Iterm, slope, cTerm, εq, _, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    _, hK, stop⟩ := lastMode_sampledCompactStopAt_of_forwardBound W hW F s hscale hchart
      H lo hH hlo (fun w M hs hχ => (hFrame w M hs hχ).1)
  have hfloor (w : W) : s.val ≤ (F w).s₀.val := (hscale w).ge
  obtain ⟨Cdet, hCdet, Nd, hdet⟩ :=
    sampledDeletedDeterminant_comparison_of_scaleFloor W hW F s.val H s.property hH hfloor hchart
  obtain ⟨_, _, c, A₂, B₂, _, _, hc, hA₂, hB₂, hgeometry⟩ :=
    lastMode_sampledCompactDispersionBounds_of_scaleFloor W hW F s.val s.property hfloor hchart
  obtain ⟨_, Cbare, _, hBareBound, Nb, hbare⟩ :=
    lastMode_sampledBare_bounds_of_uniformDispersion H lo s.val c A₂ B₂ hH hlo hc hA₂.le hB₂.le
  obtain ⟨εm, Cmark, hεm, hCmark, insert⟩ :=
    witnessMovingUnnormalizedInsertion_le_of_certifiedSeedAndTrims A MP lo (2 * lo) B.inverseBound Iterm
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
  obtain ⟨hZ, hInvTerm, hSlope, _, stopAt⟩ := stop w M hscaleD hchi hcut
    (MP.C * (δ β) ^ 2) hη (hηsmall.trans (min_le_right _ _)) hRatio
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    (hFrame w M hscaleD hchi).2 (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
  have hz (j : ℕ) := (hRatio j).trans (hηsmall.trans ((min_le_right _ _).trans hquarter))
  dsimp only
  intro T hT hN y hy
  have hShape := A.bounded_shape T hT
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
    insert β hβ ξ hξ D M.interaction M.history hCert hMin hMax hBudget hStep hReal hHistory hSlope hRatio hδ₁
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
/-- §5.6 [`sec:interacting-witnesses`]. The compact signed first step and the localized
forcing run at the prescribed flow and vacuum calculi. The terminals use
the stop at the frame's lower endpoint and the bulk scalar of the same
realized member. The supplied first-step exponent pays localization at this frame. The
size cutoff precedes the torus, twist, anchor and insertion, and the
estimate is on the unnormalized coefficient. -/
theorem witnessSampledMarkedReadoutsFor_of_framedSeed_atRadius
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (B : LastModeSampledFrameCalculus A.shapeConstant)
    (r Cforce : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt B.flow s.val r Cforce)
    (marked : RGMarkedEnvelopeBounds A)
    (cut : W → TorusFirstStepCutoff) (aQ cQ : ℝ) (hcQ : 0 < cQ)
    (hFirst : WitnessMovingFirstIntegrationCompactBoundAt A marked W (fun w => (F w).toFast) cut aQ cQ)
    (hFrame : B.Supports F s)
    (hSpatial : B.flow.κ * Real.sqrt s.val ≤ aQ)
    (hDegree : 2 * (B.flow.ρ * Real.sqrt s.val) ≤ cQ) :
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
      0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
    ∀ (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    WitnessSampledMarkedSeedFor A W F s cut B MP uvRate amplitude Cuv Ready →
    WitnessSampledMarkedNumeratorFor A marked W F B.flow Ready := by
  obtain ⟨A₁, rate, hA₁, hRate₁, hMarked⟩ :=
    witnessMovingPhysicalCoefficient_le_of_compactBoundAt_and_sampledStop A marked W
      (fun w => (F w).toFast) cut cQ hcQ aQ hFirst
  intro MP uvRate amplitude Cuv hRate hAmp hCuv Ready hmember
  obtain ⟨Cmark, hCmark, hRead⟩ :=
    witnessSampledInsertionNumeratorFor_of_framedSeed A W hW F s hscale hchart B
      r Cforce hr hForcing cut aQ cQ hFrame hSpatial hDegree MP uvRate amplitude Cuv
      hRate hAmp hCuv Ready hmember
  unfold WitnessSampledMarkedSeedFor at hmember
  refine ⟨Cmark * A₁, rate, mul_pos hCmark hA₁, hRate₁, ?_⟩
  filter_upwards [hRead, hmember, hMarked Cmark hCmark] with β hRead hmember hMarkedβ
  intro hβ
  obtain ⟨Nr, hRead⟩ := hRead hβ
  obtain ⟨Nu, hmember⟩ := hmember hβ
  obtain ⟨Nm, hMarkedβ⟩ := hMarkedβ hβ
  refine ⟨max Nr (max Nu Nm), ?_⟩
  intro ξ hξ w M hReady
  obtain ⟨_, _, _, hw, hmu, hPlateau, _⟩ := hmember ξ hξ w M hReady
  dsimp only
  intro T hT hN y hy x l hl
  obtain ⟨S, hSame, hInsertion⟩ := hRead ξ hξ w M hReady T hT
    ((le_max_left _ _).trans hN) y hy
  have hFast : sourceFastSetup S.family S.member = (F w).physicalSetup M.param :=
    congrArg (fun t : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar => sourceFastSetup t.1 t.2) hSame
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history B.flow.ρ B.flow.cΓ M.ultravioletScalar
  have hMarkedT := hMarkedβ ξ hξ T hT
    ((le_max_right Nu Nm).trans ((le_max_right _ _).trans hN)) w M.param y hy S hFast
    (by rw [hFast]; exact hmu) (by rw [hFast]; exact hPlateau) Δ
  have hMarkedT := hMarkedT (fun x q Q hQ => by
    rw [hFast]
    exact hInsertion x q Q hQ) x l hl
  rw [hw, hFast] at hMarkedT
  exact hMarkedT

set_option backward.isDefEq.respectTransparency false in
/-- §5.6 [`sec:interacting-witnesses`]. The compact signed first step and the localized
forcing run at the prescribed flow and vacuum calculi. The terminals use
the stop at the frame's lower endpoint and the bulk scalar of the same
realized member. The size cutoff precedes the torus, twist, anchor and
insertion, and the estimate is on the unnormalized coefficient. -/
theorem witnessSampledMarkedReadoutsFor_of_framedSeed
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (hW : IsCompact W)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (hscale : ∀ w, (F w).s₀.val = s.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights)
    (B : LastModeSampledFrameCalculus A.shapeConstant)
    (r Cforce : ℝ) (hr : 0 < r)
    (hForcing : WitnessSampledPhysicalForcingOnShellsAt B.flow s.val r Cforce)
    (marked : RGMarkedEnvelopeBounds A)
    (cut : W → TorusFirstStepCutoff) (cQ : ℝ) (hcQ : 0 < cQ)
    (hFirst : WitnessMovingFirstIntegrationCompactBound A marked W (fun w => (F w).toFast) cut cQ) :
    ∃ aQ : ℝ, 0 < aQ ∧
    (B.Supports F s →
    B.flow.κ * Real.sqrt s.val ≤ aQ →
    2 * (B.flow.ρ * Real.sqrt s.val) ≤ cQ →
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
      0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
    ∀ (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    WitnessSampledMarkedSeedFor A W F s cut B MP uvRate amplitude Cuv Ready →
    WitnessSampledMarkedNumeratorFor A marked W F B.flow Ready) := by
  obtain ⟨aQ, haQ, hFirst⟩ := hFirst.exists_atRadius
  refine ⟨aQ, haQ, fun hFrame hSpatial hDegree => ?_⟩
  exact witnessSampledMarkedReadoutsFor_of_framedSeed_atRadius A W hW F s hscale hchart B
    r Cforce hr hForcing marked cut aQ cQ hcQ hFirst hFrame hSpatial hDegree

/-- Reserve the marked degrees before the first-step family is fixed.
At the selected cutoff, run the marked flow with those degrees and
return its physical coefficient at the normalization of the original
frame. The same sampled chart, stopping interval and bulk scalar enter
both estimates (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessSampledMarkedReadoutsFor_of_localizedFrameSeed :
    ∃ κMax > 0,
    ∀ {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
      (B : LastModeSampledFrameCalculus A.shapeConstant), B.flow.κ ≤ κMax →
    ∃ B' : LastModeSampledFrameCalculus A.shapeConstant,
      B'.lo = B.lo ∧ B'.flow.κ = B.flow.κ ∧
    ∀ (W : Set NormalizedLiquidWeight) (_hW : IsCompact W)
      (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x}),
    (∀ w, (F w).s₀.val = s.val) →
    (∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) →
    ∀ (marked : RGMarkedEnvelopeBounds A) (cut : W → TorusFirstStepCutoff) (cQ : ℝ), 0 < cQ →
    WitnessMovingFirstIntegrationCompactBound A marked W (fun w => (F w).toFast) cut cQ →
    ∃ aQ : ℝ, 0 < aQ ∧
    (B.Supports F s →
    B'.flow.κ * Real.sqrt s.val ≤ aQ →
    2 * (B'.flow.ρ * Real.sqrt s.val) ≤ cQ →
    ∀ (MP : CoefficientRgMatchedFlowParameters) (uvRate amplitude Cuv : ℝ),
      0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
    ∀ (Ready : ∀ (β : ℝ), β ∈ A.betaRange → ∀ ξ : Ξ, ξ ∈ A.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop),
    WitnessSampledMarkedSeedFor A W F s cut B' MP uvRate amplitude Cuv Ready →
    WitnessSampledMarkedNumeratorFor A marked W F B.flow Ready) := by
  obtain ⟨_, _, κMax, _, _, hκMax, forcing, prepare⟩ := witnessSampledFrameCalculus_with_localizedForcing
  refine ⟨κMax, hκMax, ?_⟩
  intro Ξ _ A B hκ
  obtain ⟨B', hlo, hBκ, _, hGram, hReserve, supports⟩ := prepare B hκ
  refine ⟨B', hlo, hBκ, ?_⟩
  intro W hW F s hscale hchart marked cut cQ hcQ hFirst
  obtain ⟨r, Cforce, hr, _, _, hForcing⟩ := forcing B'.flow hReserve s.val s.property
  obtain ⟨aQ, haQ, read⟩ := witnessSampledMarkedReadoutsFor_of_framedSeed A W hW F s
    hscale hchart B' r Cforce hr hForcing marked cut cQ hcQ hFirst
  refine ⟨aQ, haQ, ?_⟩
  intro hB hSpatial hDegree MP uvRate amplitude Cuv hRate hAmp hCuv Ready hSeed
  obtain ⟨C, c, hC, hc, hNum⟩ := read (supports F s hB) hSpatial hDegree MP uvRate amplitude Cuv
    hRate hAmp hCuv Ready hSeed
  refine ⟨C, c, hC, hc, hNum.mono fun β hβ hb => ?_⟩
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

end TiltedIsing.Impl.Transfer
