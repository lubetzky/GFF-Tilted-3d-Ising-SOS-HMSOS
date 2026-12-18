-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledUltravioletSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalSeed
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExceptionalSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalFullChart
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalSeed
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowConvergence
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedChartComparison
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
public import TiltedIsing.Impl.RG.FirstStepFamilyRows
public import TiltedIsing.Impl.RG.WitnessMovingDiagUVSeed
public import TiltedIsing.Impl.RG.WitnessMovingDiagExceptionalReserve
public import TiltedIsing.Impl.RG.WitnessMovingDiagRegularChart
public import TiltedIsing.Impl.RG.WitnessMovingDiagTrims
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux2
import Mathlib.Tactic

/-! # The sampled ultraviolet readout with spatial reserve on the diagonal slices (port of `lastMode_sampledUltravioletReadout_with_spatialReserve`) -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge
  TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
open scoped Classical BigOperators ENNReal FirstSourceGaussianBanach
open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology ComplexConjugate FirstSourceGaussianBanach

noncomputable section

set_option backward.isDefEq.respectTransparency false in
/-- Apply both first-step trims and the signed ultraviolet comparison
to the member's exact compensated input. The scalar is the planar vacuum
at that input. The error is written in the units of the sampled restart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). With twice the required
spatial rate available, the size cutoff at each temperature absorbs
the comparison's temperature dependence. -/
theorem lastMode_sampledUltravioletReadout_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (activity : {x : ℝ // 0 < x})
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = C₁.scale)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : activity.val * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : activity.val * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * activity.val) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (aTrim : {x : ℝ // 0 < x}) (rate : ℝ) (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < rate ∧
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
      LastModeSampledUVSpatialReserves C₁ p extRate rowRadius cD aB sE ∧
      aTrim.val = lastMode_planarSpatialReserve p C₁ ∧
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (Cflow Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cflow →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = Cflow.κ →
      ∀ (ε : ConditionalRGDegreeParameter), Cflow.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ sMin sMax ηTrim : ℝ, 0 < sMin → sMax ≤ 1 → 0 < ηTrim → MP.cd < rate →
      4 / ε.val * Real.sqrt sMax ≤ MP.c.val →
      2 * Cflow.κ * Real.sqrt sMax + ηTrim ≤ aTrim.val →
      ∀ (uvRate amplitude Cuv : ℝ),
        0 < uvRate → 0 ≤ amplitude → 0 ≤ Cuv →
        (MP.cd ≤ min bB (min c b) ∨
          2 * uvRate ≤ min (min cB a / Real.sqrt (6 * F.shapeConstant * sMax))
            ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt sMax)) →
        uvRate ≤ min (min cB a / Real.sqrt (6 * F.shapeConstant * sMax))
          ((2 * η * min F.cstar (18 * F.shapeConstant)⁻¹) / Real.sqrt sMax) →
        (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * MP.Cd →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    let out := torusFirstStepImageSiteEquiv T
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y MP.c.val out →
    ∀ {E : DressedDispersionSourceExactZeroFamily}
      (M : LastModeSampledNormalizationMember E),
    let P := M.chart
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    s = setup.s0.val → sMin ≤ s → s ≤ sMax →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * MP.r.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) MP.a MP.c ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      MP.a MP.c MP.r p₀ hsep hK).toJetKernel
    M.interaction = coefficientRgCompensatedInitialInteraction bulk s setup.y →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    2 * Cflow.ρ * Real.sqrt s ≤ MP.c.val →
    (Cflow.κ / 2) * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ‖grassmannScalarPart (torusFirstStepSiteCount T) (∑' j, log j) -
      (rgTorusVolume T : ℂ) * M.ultravioletScalar‖ ≤ Cuv * δ →
    LastModeSampledUltravioletReadout hT β ξ S cut M MP Cflow Cvac uvRate amplitude Cuv := by
  obtain ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, hReserveTrim, huv⟩ :=
    lastMode_sampledUltravioletAndTrims_with_spatialReserve_diag F hHpos hexistence hparity K family
      cutOf C₁ activity hcut p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hRegularCost hPlanarCost
  refine ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, hReserveTrim, ?_⟩
  intro MP hActivity
  subst activity
  intro Cflow Cvac hcalc hcalcVac hκ ε hρε hρvac sMin sMax ηTrim hsMin hsMax hηTrim
    hRate hDegree hMargin uvRate amplitude Cuv huvr hAmp _ hcd hspatial hsize
  have hβ₀ : ∀ᶠ β : ℝ in atTop, 0 ≤ β := eventually_ge_atTop 0
  filter_upwards [huv MP rfl Cflow Cvac hcalc hcalcVac hκ ε hρε hρvac sMin sMax ηTrim
    hsMin hsMax hηTrim hRate hDegree hMargin, hβ₀] with β huv hβ₀
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨N, huv⟩ := huv hβ
  have hEx : 0 ≤ 2 * η * min F.cstar (18 * F.shapeConstant)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) hη.le)
      (le_min F.cstar_pos.le (inv_nonneg.mpr (mul_nonneg (by norm_num) hHpos.le)))
  obtain ⟨Nnative, hNnative⟩ := lastMode_sampledUvError_nativeCutoff hHpos
    hsMin hβ₀ MP.Cd_pos MP.cd_pos.le hAmp hBB hC hB hbB.le hc.le hb.le hEx huvr hcd hspatial hsize
  refine ⟨max N Nnative, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut y hy₀ hy₁ hy₂ S z hF hmu hcov hscale hext out log hsum
    htuple E M P setup p₀ s hOuter hsmin hsmax hCenter hCoord hChi L packing hsep hK bulk hV
    δ hρReserve hκReserve hScalar
  obtain ⟨_, hVfull, hTrim, hTrimVac, hSeed⟩ :=
    huv ξ hξ Q T hT ((le_max_left _ _).trans hN) w D hw y hy₀ hy₁ hy₂ S z hF hmu hcov hscale hext out hsum htuple
      P hOuter hsmin hsmax hCenter hCoord hChi L packing hsep hK M.interaction hV hρReserve hκReserve
  have hs : 0 < s := div_pos P.shell.dStar.property (by positivity)
  let κ := Cflow.κ / 2
  let Γ := torusFirstStepModePeriodLattice T
  let θ := (torusFirstStepOrientationCharacter y)⁻¹
  let τ := finiteVolumeBBFFlavorTwist p₀ θ
  let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
    (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
      else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
  have hVfin : M.interaction.FiniteAt κ Cflow.ρ s :=
    (M.interaction.normAt_le_of_spatialWeight_le hs.le (half_le_self Cflow.κ_pos.le)).trans_lt hVfull
  have hθ (x : HexCoord) : ‖θ x‖ = 1 := by
    change ‖(torusFirstStepOrientationCharacter y)⁻¹ x‖ = 1
    rw [AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one]
  have hτ (ν : Fin 2) (x : HexCoord) : ‖τ ν x‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel ν) (p₀ ν) x * θ x‖ = 1
    rw [norm_mul, hθ, mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have hphase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) (x : Γ) :
      ‖phase n α i x‖ = 1 := by
    dsimp only [phase, AddChar.compAddMonoidHom_apply]
    split
    · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
    · exact hτ _ _
  let grid := (Fintype.equivFin (FiniteVolumeBBFGrid Γ)).symm
  let hρ : 0 < Cflow.ρ := zero_lt_one.trans_le Cflow.rho_ge_one
  let U := witnessGridChartAlternating Γ τ hτ κ Cflow.ρ s hρ hs
    (S.ultravioletSignedSameGridChart β ξ hT cut MP.c.val out p₀ κ Cflow.ρ s hρ hs +
      lastMode_compensatingChart Γ τ κ Cflow.ρ s setup)
  obtain ⟨hBalanced, hIdentity, hError⟩ := hSeed hVfin hτ hphase grid
  refine ⟨hTrim, hTrimVac, hphase, hVfin, U, hsum, hScalar, ?_, hBalanced, hIdentity⟩
  have hδ : 0 ≤ δ := mul_nonneg MP.Cd_pos.le (Real.exp_nonneg _)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hAmp hδ) (Real.exp_nonneg _))).mp
  refine hError.trans ?_
  have hNreal : (1 : ℝ) ≤ (T.scale : ℝ) := by
    simpa only [Nat.cast_one] using
      (Nat.cast_le.mpr (Nat.succ_le_of_lt T.scale.pos) : ((1 : ℕ) : ℝ) ≤ (T.scale : ℝ))
  have hNn : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  refine le_trans (add_le_add le_rfl (add_le_add
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sqrtDecay_slice_le_family F hβ a _ ha.le hNn) (by positivity)) (by positivity)))
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (thresholdDecay_slice_le_family F hβ η _ hη.le hNn) (by positivity)) (by positivity)))))
    (hNnative T.scale ((le_max_right _ _).trans hN) hNreal s hsmin hsmax)

end

end TiltedIsing.Impl.RG.Weak51

