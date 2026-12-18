-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalMember
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalNormalization
public import TiltedIsing.Impl.Transfer.LastModeF54SampledFramedStop
import Mathlib.Tactic

/-! # Sampled stopped normalization with its physical frame -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- The finite readout of one sampled member, with the scalar and chart
fixed before the torus and twist. The frame certificates are retained for
the same stopped coordinates as the partition identity (§5.5.2 [`sec:finite-volume-sources`]). -/
@[expose] def LastModeSampledStoppedReadoutWithFrameAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (N₀ : ℕ) (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ) : Prop :=
  let P := F.physicalSetup M.param
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet M.chart M.history.lambda)
  let Δ := lastMode_sampledBulkScalar M.chart M.interaction M.history C.ρ C.cΓ M.ultravioletScalar
  (∀ j, 0 < R.Z j) ∧ (∀ j, |R.z (j + 1)| ≤ 1 / 4) ∧
  ∀ T (hT : T ∈ D.tori), N₀ ≤ T.scale → ∀ y (hy : IsUnitTwist y),
  ∃ S : LastModeMovingCoordinates T y,
    (⟨S.family, S.member⟩ : Σ G : DressedDispersionSourceFastFamily,
      DressedSourceParameter G.s₀.val G.bStar) = ⟨F.toFast, M.param⟩ ∧
    lo ≤ (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ∧
    (T.scale : ℝ) * infraredScale M.chart.shell (S.J + 1) ≤ 2 * lo ∧
    (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff M.chart j (S.q ν) = 1) ∧
    S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) ∧
    (∀ ν, rgFourierProjection (M.chart.shell.p ν + S.q ν) = S.mode ν ∧
      ‖S.q ν‖ = dist (S.mode ν) (rgFourierProjection (M.chart.shell.p ν))) ∧
    ∃ data : WitnessLastModeZeroSource T y (rgDressedFourierDispersion P) Δ
      (rgBerezin D β hβ ξ hξ T hT w.toLiquidHoneycombWeights y hy.1 (fun _ => 0)) (Cr * δ),
      data.plusZero = rgFourierProjection (M.chart.shell.p 0) ∧
      data.minusZero = rgFourierProjection (M.chart.shell.p 1) ∧
      data.plusMode = S.mode 0 ∧ data.minusMode = S.mode 1 ∧
      let bare (ν : Fin 2) :=
        let L := linearDispersion M.chart.shell ν (S.q ν)
        (T.scale : ℂ) * (L + (localDispersion M.chart.shell ν (S.q ν) - L) / (R.Z S.J : ℂ))
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data

/-- Finite readouts with a common cutoff for every admissible sampled
member. The admissibility predicate can pin the compensated first step
and history independently at each temperature and weight. -/
@[expose] def LastModeSampledStoppedReadoutsWithFrameFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M → LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

/-- The actual finite readouts at the member's torus-independent bulk scalar.
The cutoff precedes the weight, torus and twist (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeSampledStoppedReadoutsWithFrame
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (C : JetFlowConstants) (δ : ℝ → ℝ)
    (Cr Cu : ℝ) : Prop :=
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
      ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W),
      let M := member β hβ ξ hξ w
      LastModeSampledStoppedReadoutWithFrameAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu

/-- A uniform readout applies to any family of admissible members. -/
theorem LastModeSampledStoppedReadoutsWithFrameFor.select
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop}
    (hread : LastModeSampledStoppedReadoutsWithFrameFor D W F lo Ready C δ Cr Cu)
    (member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w))
    (hReady : ∀ᶠ β in atTop, ∀ (hβ : β ∈ D.betaRange) ξ (hξ : ξ ∈ D.parameterRange) (w : W),
      Ready β hβ ξ hξ w (member β hβ ξ hξ w)) :
    LastModeSampledStoppedReadoutsWithFrame D W F lo member C δ Cr Cu := by
  filter_upwards [hread, hReady] with β hread hReady
  intro hβ
  obtain ⟨N, hN⟩ := hread hβ
  exact ⟨N, fun ξ hξ w => hN ξ hξ w _ (hReady hβ ξ hξ w)⟩

/-- Forget the frame certificates and keep the zero-source readouts. -/
theorem LastModeSampledStoppedReadoutsWithFrame.toReadouts
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {member : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w)}
    (h : LastModeSampledStoppedReadoutsWithFrame D W F lo member C δ Cr Cu) :
    LastModeSampledStoppedReadouts D W F lo member C δ Cr Cu := by
  filter_upwards [h] with β h
  intro hβ
  obtain ⟨N, hN⟩ := h hβ
  refine ⟨N, ?_⟩
  intro ξ hξ w
  obtain ⟨hZ, hz, hstop⟩ := hN ξ hξ w
  refine ⟨hZ, hz, ?_⟩
  intro T hT hsize y hy
  obtain ⟨S, _, hlo, _, _, _, hq, hdata⟩ := hstop T hT hsize y hy
  exact ⟨S, hlo, hq, hdata⟩

/-- Shell estimates at one sampled member, with the calculi and stop
fixed by the caller. The causal history supplies the normalization ratios. -/
@[expose] def LastModeSampledFrameShellsAt
    {F : DressedDispersionSourceExactZeroFamily} (M : LastModeSampledNormalizationMember F)
    (H lo I cPlanar ε : ℝ) (C Cvac : JetFlowConstants) : Prop :=
  let D := M.chart
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D M.history.lambda)
  let g := criticalCausalShells (criticalHalfCutoff D)
    (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
    R.z R.Z false
  let ζ j := 1 + (R.z (j + 1) : ℂ)
  (∀ j, |R.z (j + 1)| ≤ ε) →
    ‖jetAdaptedMomentumInverse D‖ ≤ I ∧
    LastModeSampledF54ShellBudget D g ζ H lo C ∧
    (∀ j, SourceRGShellBounds D j C.κ C.c₁ cPlanar (g j)) ∧
    ∀ j, ‖ζ j - 1‖ ≤ Cvac.ε₀ ∧ SourceRGShellBounds D j Cvac.κ Cvac.c₁ Cvac.cΓ (g j)

set_option backward.isDefEq.respectTransparency false in
/-- Use one stopping interval and the same flow and vacuum calculi in
the ultraviolet input and the framed readout (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_sampledStoppedReadoutsWithFrameFor_of_shells_and_memberCutoffAndUltraviolet
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight)
    (F : W → DressedDispersionSourceExactZeroFamily) (s : {x : ℝ // 0 < x})
    (lo I cPlanar εs : ℝ) (C Cvac : JetFlowConstants)
    (hlo : 0 < lo) (hI : 1 ≤ I) (hcPlanar : 0 < cPlanar) (hεs : 0 < εs)
    (hcalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    (hcalcVac : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac)
    (hκ : Cvac.κ = C.κ) (hρ : (5 / 4 : ℝ) * C.ρ ≤ Cvac.ρ)
    (hGram : C.cΓ = lastMode_physicalShellGramCost A.shapeConstant I lo C.c₁ cPlanar)
    (hStop : LastModeSampledCompactStopAt F s A.shapeConstant lo)
    (shells : ∀ (w : W) (M : LastModeSampledNormalizationMember (F w)),
      M.chart.shell.dStar.val = s.val → M.chart.shell.chi = honeycombShellCutoff →
      LastModeSampledFrameShellsAt M A.shapeConstant lo I cPlanar εs C Cvac) :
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
      LastModeSampledStoppedReadoutsWithFrameFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  let H := A.shapeConstant
  obtain ⟨Iterm, slope, cTerm, εq, K₂, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := hStop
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
  obtain ⟨hInv, hBudget, hShell, hShellVac⟩ :=
    shells w M hscaleD hchi (fun j => (hRatio j).trans (hηsmall.trans (min_le_left _ _)))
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
  let readTail := readout β hβ ξ hξ D M.interaction M.history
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
/-- With the compact chart and shell calculus fixed, each realized
member can carry its own physical exterior cutoff. It is selected
before the torus and twist, and the readout constants and size cutoff
are still uniform over the members (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem lastMode_sampledStoppedReadoutsWithFrameFor_of_memberCutoffAndUltraviolet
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
      LastModeSampledStoppedReadoutsWithFrameFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  let H := A.shapeConstant
  have hH : 0 < H := A.shapeConstant_pos
  obtain ⟨lo, Iterm, slope, cTerm, εq, K₂, K, Ns, hlo, hIterm, hslope, hcTerm, hεq, hquarter,
    hK₂, hK, stop⟩ := lastMode_sampledCompactStop_of_memberChart W hW F s hscale hchart H hH
  obtain ⟨I, cPlanar, εs, C, Cvac, hI, hcPlanar, hεs, _, hcalc, hGram, hκMax', hκ, _, hρ,
    hcalcVac, shells⟩ :=
    lastMode_sampledCompactF54Budget_of_scaleFloor W hW F s.val H lo κMax
      s.property hH hlo hκMax (fun w => (hscale w).ge) hchart
  refine ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, ?_⟩
  have hStop : LastModeSampledCompactStopAt F s H lo :=
    ⟨Iterm, slope, cTerm, εq, K₂, K, Ns, hIterm, hslope, hcTerm, hεq, hquarter, hK₂, hK, stop⟩
  refine lastMode_sampledStoppedReadoutsWithFrameFor_of_shells_and_memberCutoffAndUltraviolet
    A W F s lo I cPlanar εs C Cvac hlo hI hcPlanar hεs hcalc hcalcVac hκ hρ hGram hStop ?_
  intro w M hscaleD hchi hz
  obtain ⟨hInv, _, hBudget, hShell, hShellVac⟩ := shells w M.param M.chart
    M.coordinate_eq M.symbol_eq M.centers_eq hchi (hscaleD.trans (hscale w).symm) M.history hz
  exact ⟨hInv, hBudget, hShell, hShellVac⟩

set_option backward.isDefEq.respectTransparency false in
/-- Derive the stopped readouts from the tuned sampled member and its
signed ultraviolet data. The shell and Gram budgets, stopping window,
quadratic density and error, and terminal bounds all use compact
constants chosen before the member and torus (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledStoppedReadoutsWithFrameFor_of_memberAndUltraviolet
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
      LastModeSampledStoppedReadoutsWithFrameFor A W F lo Ready C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  obtain ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, read⟩ :=
    lastMode_sampledStoppedReadoutsWithFrameFor_of_memberCutoffAndUltraviolet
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
theorem lastMode_sampledStoppedReadoutsWithFrame_of_memberAndUltraviolet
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
      LastModeSampledStoppedReadoutsWithFrame A W F lo member C (coefficientRgMovingScale MP.Cd MP.cd) Cr Cu := by
  obtain ⟨lo, C, Cvac, hlo, hκMax', hκ, hρ, hcalc, hcalcVac, read⟩ :=
    lastMode_sampledStoppedReadoutsWithFrameFor_of_memberAndUltraviolet A W hW F s hscale hchart κMax hκMax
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
