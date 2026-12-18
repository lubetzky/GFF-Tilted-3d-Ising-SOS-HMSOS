-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledIncomingAction
public import TiltedIsing.Impl.Transfer.LastModeF54SampledRetainedPolynomial
import all TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import all TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import all TiltedIsing.Impl.Transfer.LastModeMovingReflectedReadout
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveBareReadout
import all TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedFast
import all TiltedIsing.Impl.Transfer.WitnessMovingMatchedChart
import all TiltedIsing.Impl.Transfer.LastModeF54SampledRetainedPolynomial
import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalPolynomial
import Mathlib.Tactic

/-! # Quantitative incoming chart on the literal stopped polynomial -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Dimers Lozenge Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

/-- Compact-uniform constants for the ordinary chart comparison. -/
structure LastModeSampledIncomingBounds where
  rate : ℝ
  mass : ℝ
  wind : ℝ
  rate_pos : 0 < rate
  mass_nonneg : 0 ≤ mass
  wind_nonneg : 0 ≤ wind

/-- Compare one ordinary incoming history to the periodized planar sampled
input. The corrected input also carries both ordinary order sums
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] def LastModeSampledIncomingPrefixEstimates
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (T : RGTorusShape)
    {y : Fin 3 → ℂ} (_hy : IsUnitTwist y)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (C : JetFlowConstants) (V : JetKernel D.shell.p) (δ : ℝ)
    (bounds : LastModeSampledIncomingBounds) (J : ℕ)
    (U : ℕ → FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) : Prop :=
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, show ‖θ x‖ = 1 by
      change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
      rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one], mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) :=
    (if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
      else τ (infraredLabelFlavor (α j.succ).1)).compAddMonoidHom Γ.subtype
  let hphase (n : ℕ) (α : Fin (n + 2) → JetLeg) (j : Fin (n + 1)) (γ : Γ) :
      ‖phase n α j γ‖ = 1 := by
    change ‖(if (α j.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α j.succ).1))⁻¹
      else τ (infraredLabelFlavor (α j.succ).1)) γ.val‖ = 1
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  let s := infraredScale D.shell
  let κ := C.κ / 2
  let hρ := zero_lt_one.trans_le C.rho_ge_one
  let hs (j : ℕ) : 0 < s j := div_pos D.shell.dStar.property (by positivity)
  let A := lastModeSampledIncomingCorrection D H Γ τ hτ κ C.ρ hρ
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
  let ζ j := 1 + (R.z (j + 1) : ℂ)
  let Dh := criticalHalfCutoff D
  let g := criticalCausalShells Dh
    (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
  let history := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
  letI := jetF54SamplingKernel D
  let input j := (sourceRGIntegration D g).flowInput D.shell history V j
  let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid κ C.ρ (s j)
  let cov j := finiteVolumeBBFGridCovariance Γ τ grid (g j)
  let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d :=
    (Real.sqrt (R.Z j / R.Z (j + 1)) : ℂ) • LinearMap.id
  ∃ sampled : ℕ → FiniteVolumeJetChart Γ,
    (∀ j < J, ∃ hf : (input j).FiniteAt κ C.ρ (s j),
      sampled j + A j = (input j).periodizedChart Γ phase hphase κ C.ρ
        (s j) (half_pos C.κ_pos).le hρ (hs j) hf) ∧
    (∀ j < J, ‖U j - sampled j‖ ≤
      bounds.wind * δ * Real.exp (-(bounds.rate / 2) * Real.sqrt ((T.scale : ℝ) * s j))) ∧
    (∀ j < J, ‖sampled j + A j‖ ≤ bounds.mass * δ) ∧
    ∀ j < J, (C.c₁ / C.cΓ) * ‖U j + A j‖ / 2 ≤ 1 / 32 ∧
      (let order := finiteVolumeBBFGridOrderChart Γ d τ (g j) κ C.ρ (s j) C.cΓ hρ
        (hs j) (ζ j) (U j + A j)
       Summable (fun r => ‖order r‖)) ∧
      Summable (fun r => ‖grassmannScalarPart d
        (finiteVolumeBBFGridLogCoefficient (cov j) (f j) (read j (U j + A j)) r)‖)

/-- The literal stopped polynomial and the quantitative estimates share one incoming history. -/
@[expose] def LastModeSampledQuantitativeIncomingChartAt
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {T : RGTorusShape} {y : Fin 3 → ℂ}
    (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori) (hy : IsUnitTwist y) (S : LastModeMovingCoordinates T y)
    (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory)
    (cut : TorusFirstStepCutoff) (c : ℝ) {n d : ℕ}
    (out : Fin (2 * n) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (C : JetFlowConstants) (V : ℝ) (interaction : JetKernel D.shell.p)
    (δ : ℝ) (bounds : LastModeSampledIncomingBounds) : Prop :=
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
  let G := lastModeSampledIncomingShells D H Γ θ grid
  let W := ∑' r, S.ultravioletSiteLog β ξ hT cut c out r
  let φ := lastModeSpatialGridMap y (c / Real.sqrt cut.cutoff.d.1)
    (c * Real.sqrt cut.cutoff.d.1) out grid D.shell.p
  let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
    (torusFirstStepActualModeMomentum y (grid i).2⁻¹)
  let seed := ExteriorAlgebra.map ((firstBulkDualGeneratorMap d).comp φ)
    (W - grassmannScalarPart n W • 1) + bilinearForm d (Matrix.diagonal a)
  let J := S.J + 1
  let project j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (G.active j))
  let read j := finiteVolumeBBFGridChartPolynomial Γ D.shell.p τ grid (C.κ / 2) C.ρ
    (infraredScale D.shell j)
  let hρ := zero_lt_one.trans_le C.rho_ge_one
  let hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (D.shell.p ν) x * θ x‖ = 1
    rw [norm_mul, show ‖θ x‖ = 1 by
      change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
      rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one], mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  let A := lastModeSampledIncomingCorrection D H Γ τ hτ (C.κ / 2) C.ρ hρ
  (∀ b, Summable (fun r => ‖(monomialBasis n).coord b
      (S.ultravioletSiteLog β ξ hT cut c out r)‖)) ∧
  ∃ U : ℕ → FiniteVolumeJetChart Γ,
    (∀ j ≤ J, WitnessGridChartBalanced (U j)) ∧ ‖U J‖ ≤ V ∧
    (∀ j ≤ J, project j (G.action seed j) = project j (read j (U j))) ∧
    (∀ j < J, project j (G.action seed j + bilinearForm d (G.kinetic j)) =
      project j (read j (U j + A j))) ∧
    LastModeSampledIncomingPrefixEstimates D H T hy grid C interaction δ bounds J U

set_option backward.isDefEq.respectTransparency false in
@[expose] def LastModeSampledStoppedReadoutWithQuantitativeIncomingAt
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {F : DressedDispersionSourceExactZeroFamily}
    (w : NormalizedLiquidWeight) (M : LastModeSampledNormalizationMember F)
    (N₀ : ℕ) (lo : ℝ) (C : JetFlowConstants) (δ Cr Cu : ℝ) (cut : TorusFirstStepCutoff) (c V : ℝ) (bounds : LastModeSampledIncomingBounds) : Prop :=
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
      S.polynomial D β ξ hT w.toLiquidHoneycombWeights ∅ 0 =
        data.prefactor • NormedSpace.exp data.action ∧
      ∃ up um v : ℂ, ‖up‖ + ‖um‖ + ‖v‖ ≤ Cu * δ ∧
        data.action = (bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 +
          v • (pair 0 0 * pair 1 1) ∧ LastModeSampledFourierPrefactor data ∧
          LastModeSampledQuantitativeIncomingChartAt β ξ hT hy S M.chart M.history cut c
            (torusFirstStepImageSiteEquiv T)
            (Fintype.equivFin (FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))).symm C V M.interaction δ bounds

/-- Finite readouts with a common cutoff for every admissible sampled
member. The admissibility predicate can pin the compensated first step
and history independently at each temperature and weight. -/
@[expose] def LastModeSampledStoppedReadoutsWithQuantitativeIncomingFor
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (W : Set NormalizedLiquidWeight) (F : W → DressedDispersionSourceExactZeroFamily)
    (lo : ℝ)
    (Ready : ∀ (β : ℝ), β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop)
    (C : JetFlowConstants) (δ : ℝ → ℝ) (Cr Cu : ℝ)
    (cut : W → TorusFirstStepCutoff) (c K : ℝ) (bounds : LastModeSampledIncomingBounds) : Prop :=
  ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ D.betaRange), ∃ N₀ : ℕ,
    ∀ ξ (hξ : ξ ∈ D.parameterRange) (w : W) (M : LastModeSampledNormalizationMember (F w)),
      Ready β hβ ξ hξ w M → LastModeSampledStoppedReadoutWithQuantitativeIncomingAt hβ hξ w.val M N₀ lo C (δ β) Cr Cu (cut w) c (K * δ β) bounds

set_option backward.isDefEq.respectTransparency false in
/-- Forget the extra incoming-chart certificate for the partition
normalization consumer. -/
theorem LastModeSampledStoppedReadoutsWithQuantitativeIncomingFor.toPolynomial
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {W : Set NormalizedLiquidWeight} {F : W → DressedDispersionSourceExactZeroFamily}
    {lo : ℝ} {C : JetFlowConstants} {δ : ℝ → ℝ} {Cr Cu : ℝ}
    {cut : W → TorusFirstStepCutoff} {c K : ℝ} {bounds : LastModeSampledIncomingBounds}
    {Ready : ∀ β : ℝ, β ∈ D.betaRange → ∀ ξ : Ξ, ξ ∈ D.parameterRange →
      ∀ w : W, LastModeSampledNormalizationMember (F w) → Prop}
    (h : LastModeSampledStoppedReadoutsWithQuantitativeIncomingFor D W F lo Ready C δ Cr Cu cut c K bounds) :
    LastModeSampledStoppedReadoutsWithPolynomialFor D W F lo Ready C δ Cr Cu := by
  filter_upwards [h] with β hβ hAt
  obtain ⟨N, hN⟩ := hβ hAt
  refine ⟨N, fun ξ hξ w M hM => ?_⟩
  have read := hN ξ hξ w M hM
  refine ⟨read.1, read.2.1, ?_⟩
  intro T hT hSize y hy
  obtain ⟨S, hMember, hlo, hhi, hPlateau, hScale, hq, data, hplus, hminus, hm₀, hm₁, hPoly,
    up, um, v, hbound, hAct, hFourier, _⟩ := read.2.2 T hT hSize y hy
  exact ⟨S, hMember, hlo, hhi, hPlateau, hScale, hq, data, hplus, hminus, hm₀, hm₁, hPoly,
    up, um, v, hbound, hAct, hFourier⟩

set_option backward.isDefEq.respectTransparency false in
/-- Read the incoming chart on the stop chosen from the full polynomial
certificate. The chart is selected from the full quantitative predicate. -/
theorem LastModeSampledStoppedReadoutWithQuantitativeIncomingAt.incoming
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {β : ℝ}
    {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {F : DressedDispersionSourceExactZeroFamily} {w : NormalizedLiquidWeight}
    {M : LastModeSampledNormalizationMember F} {N₀ : ℕ} {lo : ℝ} {C : JetFlowConstants}
    {δ Cr Cu : ℝ} {cut : TorusFirstStepCutoff} {c V : ℝ} {bounds : LastModeSampledIncomingBounds}
    (read : LastModeSampledStoppedReadoutWithQuantitativeIncomingAt hβ hξ w M N₀ lo C δ Cr Cu cut c V bounds)
    (T : RGTorusShape) (hT : T ∈ D.tori) (hN : N₀ ≤ T.scale)
    (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
    LastModeSampledQuantitativeIncomingChartAt β ξ hT hy (read.2.2 T hT hN y hy).choose M.chart M.history cut c
      (torusFirstStepImageSiteEquiv T)
      (Fintype.equivFin (FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))).symm C V M.interaction δ bounds := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hChart⟩ :=
    (read.2.2 T hT hN y hy).choose_spec
  exact hChart

end TiltedIsing.Impl.Transfer
