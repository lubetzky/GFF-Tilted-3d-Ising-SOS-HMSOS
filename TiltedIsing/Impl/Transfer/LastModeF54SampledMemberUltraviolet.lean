-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledUltraviolet
public import TiltedIsing.Impl.Transfer.LastModeF54SampledMemberTrim
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import Mathlib.Tactic

/-! # The compensated UV seed and both trims at the shared sampled member -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology ComplexConjugate FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Use one signed moving first integration for the ordinary trim, the
enlarged trim and the physical ultraviolet seed. The exact compensated
kernel is the member's supplied initial interaction. The constants and
thresholds precede the matched exponent, weight and finite character (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletAndTrims_uniform_atActivity
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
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
    ∀ (MP : CoefficientRgMatchedFlowParameters) (_hActivity : MP.c = activity)
      (Cflow Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cflow →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = Cflow.κ →
      ∀ (ε : ConditionalRGDegreeParameter), Cflow.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ sMin sMax ηTrim : ℝ, 0 < sMin → sMax ≤ 1 → 0 < ηTrim → MP.cd < rate →
      4 / ε.val * Real.sqrt sMax ≤ MP.c.val →
      2 * Cflow.κ * Real.sqrt sMax + ηTrim ≤ aTrim.val →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y MP.c.val out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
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
    ∀ (V : JetKernel p₀), V = coefficientRgCompensatedInitialInteraction bulk s setup.y →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let κ := Cflow.κ / 2
    let ρ := Cflow.ρ
    let hκ : 0 ≤ κ := (half_pos Cflow.κ_pos).le
    let hρ : 0 < ρ := zero_lt_one.trans_le Cflow.rho_ge_one
    2 * ρ * Real.sqrt s ≤ MP.c.val →
    κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    bulk.FiniteAt Cflow.κ ρ s ∧ V.FiniteAt Cflow.κ ρ s ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cflow.κ ρ s ≤
        ENNReal.ofReal (3 * Cflow.cS * δ) ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
        ENNReal.ofReal (3 * Cvac.cS * δ) ∧
    ∀ (hcomp : V.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut MP.c.val out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (MP.c.val / Real.sqrt cut.cutoff.d.1)
      (MP.c.val * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨aTrim, rate, hrate, htrim⟩ :=
    lastMode_sampledMemberInitialTrims_uniform_of_pressureFloor A hexistence hparity p hp C₁ activity hPlanarCost
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, ha, hcD, hC, hc, haB, hcB, hBB, hbB,
    hB, hb, hη, hsE, huv⟩ := lastMode_sampledUltravioletSeed_uniform_of_compactCharts
      A hexistence hparity K family cutOf C₁ activity.val activity.property hcut p extMass extRate
      hp hExtMass hExtRate hpress hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass
      hfast hrow sites hRegularCost hPlanarCost
  refine ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
  intro MP hActivity
  subst activity
  intro Cflow Cvac hCalc hCalcVac hκVac ε hρε hρVac sMin sMax ηTrim
    hsMin hsMax hηTrim hRate hDegree hReserve
  filter_upwards [huv, htrim Cflow Cvac hCalc hCalcVac hκVac ε hρε hρVac MP
    sMin sMax ηTrim hsMin hsMax hηTrim hRate hDegree hReserve] with β huv htrim
  intro hβ
  obtain ⟨N, huv⟩ := huv hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut y hy₀ hy₁ hy₂ S member hfamily hmu hcov hscale
    hext d out log hsum htuples P setup p₀ s hs hOuter hsLo hsHi hp₀ hA hχ L packing hsep hK
    bulk V hV δ κ ρ hκ hρ hρReserve hκReserve
  have hpressure : p ≤ freeDimerPressure D.weights := by
    rw [hw]
    exact hpress w.val w.property
  obtain ⟨hbulk, hcomp, htrim₁, htrim₂⟩ := htrim hβ ξ hξ Q D hpressure member sites L packing P
    setup.y hsLo hsHi hsep hK V hV
  refine ⟨hbulk, hcomp, htrim₁, htrim₂, ?_⟩
  have hV' : V = coefficientRgCompensatedInitialInteraction bulk setup.s0.val setup.y :=
    hV.trans (congrArg (fun t => coefficientRgCompensatedInitialInteraction bulk t setup.y) hOuter)
  rw [hV']
  intro hVfin
  have hu : bulk.FiniteAt κ ρ s :=
    (bulk.normAt_le_of_spatialWeight_le hs.le (half_le_self Cflow.κ_pos.le)).trans_lt hbulk
  exact huv ξ hξ Q T hT hN w D hw y hy₀ hy₁ hy₂ S member hfamily hmu hcov hscale hext out
    hsum htuples P hOuter hp₀ hA hχ L packing MP.a MP.c MP.r hsep hK κ ρ hκ hρ
    hρReserve hκReserve hu hVfin

set_option backward.isDefEq.respectTransparency false in
/-- Use one signed moving first integration for the ordinary trim, the
enlarged trim and the physical ultraviolet seed. The exact compensated
kernel is the member's supplied initial interaction. The constants and
thresholds precede the weight and finite character (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletAndTrims_uniform_of_matchedEndpoint
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (MP : CoefficientRgMatchedFlowParameters)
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
    (hmargin : MP.c.val * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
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
    (hRegularCost : MP.c.val * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * MP.c.val) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (aTrim : {x : ℝ // 0 < x}) (rate : ℝ) (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < rate ∧
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ (Cflow Cvac : JetFlowConstants),
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cflow →
      @JetFlowCalculusBounds lastMode_commonF54SamplingKernel Cvac →
      Cvac.κ = Cflow.κ →
      ∀ (ε : ConditionalRGDegreeParameter), Cflow.ρ ≤ ε.val⁻¹ → Cvac.ρ ≤ ε.val⁻¹ →
      ∀ sMin sMax ηTrim : ℝ, 0 < sMin → sMax ≤ 1 → 0 < ηTrim → MP.cd < rate →
      4 / ε.val * Real.sqrt sMax ≤ MP.c.val →
      2 * Cflow.κ * Real.sqrt sMax + ηTrim ≤ aTrim.val →
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y MP.c.val out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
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
    ∀ (V : JetKernel p₀), V = coefficientRgCompensatedInitialInteraction bulk s setup.y →
    let δ := coefficientRgMovingScale MP.Cd MP.cd β
    let κ := Cflow.κ / 2
    let ρ := Cflow.ρ
    let hκ : 0 ≤ κ := (half_pos Cflow.κ_pos).le
    let hρ : 0 < ρ := zero_lt_one.trans_le Cflow.rho_ge_one
    2 * ρ * Real.sqrt s ≤ MP.c.val →
    κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    bulk.FiniteAt Cflow.κ ρ s ∧ V.FiniteAt Cflow.κ ρ s ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cflow.κ ρ s ≤
        ENNReal.ofReal (3 * Cflow.cS * δ) ∧
    (@JetKernel.trim lastMode_commonF54SamplingKernel _ V P.shell 0).normAt Cvac.κ Cvac.ρ s ≤
        ENNReal.ofReal (3 * Cvac.cS * δ) ∧
    ∀ (hcomp : V.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut MP.c.val out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (MP.c.val / Real.sqrt cut.cutoff.d.1)
      (MP.c.val * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, huv⟩ :=
    lastMode_sampledUltravioletAndTrims_uniform_atActivity A hexistence hparity K family cutOf C₁
      MP.c hcut p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow sites hRegularCost hPlanarCost
  exact ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, huv MP rfl⟩

end TiltedIsing.Impl.Transfer
