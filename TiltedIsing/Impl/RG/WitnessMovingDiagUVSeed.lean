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
public import TiltedIsing.Impl.RG.WitnessMovingDiagPhysicalPlanar
public import TiltedIsing.Impl.RG.WitnessMovingDiagExceptionalReserve
public import TiltedIsing.Impl.RG.WitnessMovingDiagRegularChart
public import TiltedIsing.Impl.RG.WitnessMovingDiagTrims
public import TiltedIsing.Impl.RG.WitnessMovingDiagShapeAux
import Mathlib.Tactic

/-! # The physical chart error and the sampled ultraviolet seed with spatial reserve on the diagonal slices (ports of `...SampledUltravioletSpatialReserve`) -/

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
/-- The actual ultraviolet logarithm and the full periodized signed planar
kernel differ by the regular, omitted planar, and exceptional torus errors.
The radius and each bound are common over the weights and eligible members.
The size threshold depends only on temperature after the common class is fixed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
Each witness uses its recorded exterior radius. -/
theorem lastMode_movingUltraviolet_physicalChartError_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {I : Type*} (K : Set NormalizedLiquidWeight) (weightOf : I → K)
    (family : I → DressedDispersionSourceFastFamily)
    (cutOf : I → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (constants : I → FirstStepFamilyConstants) (hi : ℝ)
    (hConstants : ∀ i, (constants i).ordinaryMass = C₁.ordinaryMass ∧
      (constants i).rowExponent = C₁.rowExponent ∧ (constants i).rowMass = C₁.rowMass ∧
      (constants i).externalExponent = C₁.externalExponent ∧
      (constants i).externalMass = C₁.externalMass)
    (r : ℝ) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.val = (constants w).scale ∧
      C₁.scale ≤ (cutOf w).cutoff.d.val ∧ (cutOf w).cutoff.d.val ≤ hi)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass)
    (a₀ C₀ : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (hfastBounds : ∀ w, LastModeMovingFastBounds (family w) a₀ C₀ Cfast)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : ∀ i, r * lastMode_ultravioletExteriorCost (constants i) *
      Real.sqrt (constants i).scale ≤ p / 128)
    (hPlanarCost : ∀ i, firstStepFamilyExternalCostConstant (constants i) (2 * Real.exp 1 * r) *
      Real.sqrt (constants i).scale ≤ p / 32) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching)
      (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
      LastModeSampledUVSpatialReserves C₁ p extRate rowRadius cD aB sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
    ∀ (w : I) {ι : Type*} (D : FirstStepFamilyData ι (constants w)), D.weights = (weightOf w).val.toLiquidHoneycombWeights →
    let cut := cutOf w
    let M := matching D.weights
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    let colours j := (out j).2
    let v : ℂ := Fintype.card (HexCoord ⧸ Γ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if colours j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    ∀ (p₀ : Fin 2 → ℝ × ℝ) (κ ρ s : ℝ), 0 < ρ → 0 < s → 2 * ρ * Real.sqrt s ≤ r →
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    let τ := finiteVolumeBBFFlavorTwist p₀ (torusFirstStepOrientationCharacter y)⁻¹
    let rows f := lastModeUltravioletRelativeRows Γ τ
      (lastModeUltravioletMeanRows Γ (lastMode_ultravioletGroupedSiteRows colours x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let planar := lastMode_ultravioletPhysicalPlanarRows T y cut r p₀
      (movingFirstStepSignedKernel Q D L M r sites member)
    finiteVolumeJetRowNorm Γ (fun n α z =>
      planar n α z - finiteVolumeBBFAlternatingRow Γ τ (rows actual n) α z) κ ρ s ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserveRegular, hregular⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_with_scaledReserve_diag F hHpos hexistence hparity
      p hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hReserveExceptional, hexceptional⟩ :=
    lastMode_movingUltraviolet_physicalExceptionalChartError_with_spatialReserve_diag F hHpos hexistence hparity
      K weightOf family cutOf C₁.scale hi r C₁.scale_pos hr
      (fun i => ⟨(hcut i).1, (hcut i).2.1, (hcut i).2.2.2.1, (hcut i).2.2.2.2⟩) p extMass extRate hp hExtMass hExtRate hpress
      hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  obtain ⟨aB, cB, BB, bB, haB, hcB, hBB, hbB, hReservePlanar, hplan⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_with_spatialReserve_diag F hHpos hexistence hparity p hp C₁ ⟨r, hr⟩
  obtain ⟨_, _, _, _, _, _, hsum⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor_diag F hexistence hparity p hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ⟨hReserveRegular, hReservePlanar, hReserveExceptional⟩, ?_⟩
  filter_upwards [hregular, hexceptional, hplan, hsum] with β hregular hexceptional hplan hsum
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨N, hexceptional⟩ := hexceptional hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut M y hy₀ hy₁ hy₂ S member hF hbare hf hm d out
    log hlog htuple Γ x decay actual colours v nsite fourier rB rW weight
    p₀ κ ρ s hρ hs hradius hweight τ rows planar
  have hpD : p ≤ freeDimerPressure D.weights := by rw [hw]; exact hpress (weightOf w).val (weightOf w).property
  have hw' : D.weights = cut.cutoff.weights := hw.trans (hcut w).1.symm
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p₀ w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  obtain ⟨hord, hrowExp, hrowMass', hextExp, hextMass⟩ := hConstants w
  have hd : (constants w).scale = cut.cutoff.d.val := (hcut w).2.2.1.symm
  have hfloor : C₁.scale ≤ (constants w).scale := hd ▸ (hcut w).2.2.2.1
  have hreg := hregular (family w) (hfastBounds w) D hpD hfloor hord hrowExp hrowMass'
    hextExp hextMass (hRegularCost w) (hPlanarCost w) hβ ξ hξ Q T hT cut (hcut w).2.1
    y hy₀ hy₁ hy₂ S hF member hbare hw' hf hd hm out htuple
    τ hτ κ ρ s hρ hs hradius ((hweight.trans (min_le_left _ _)).trans (min_le_left _ _))
  have hex := hexceptional ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hF hbare out hlog htuple
    τ hτ κ ρ s hρ hs hradius ((hweight.trans (min_le_left _ _)).trans (min_le_right _ _))
  have hplan := hplan L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass' hextExp hextMass (hPlanarCost w) member sites T hT y p₀ cut out
    (hsum L M hβ ξ hξ Q D hpD hfloor hord hrowExp hrowMass' hextExp hextMass (hPlanarCost w) member sites T hT y).1 κ ρ s hρ hs hradius
    (hweight.trans (min_le_right _ _))
  let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern (F.slice β) T //
    ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)}
  let coeff (U : Finset (Fin (2 * d))) := ∑' m : ℕ, ∑' P : Regular m,
    lastMode_regularBulkFibreCoordinate Q L M
      (fun j => (F.slice β).planarLift T hT (P.val j).val (P.val j).property)
      (fun j => torusFirstTrees_canonicalLift_injective (F.slice β) T hT (P.val j))
      y D member r out sites U / ((m + 1).factorial : ℂ)
  let bulk U := if (U.filter (fun j => colours j = true)).card =
      (U.filter (fun j => colours j = false)).card then coeff U else 0
  let regular : FiniteVolumeJetRows Γ := fun n α x =>
    finiteVolumeBBFAlternatingRow Γ τ (rows bulk n) α x
  let finite : FiniteVolumeJetRows Γ := fun n α x =>
    finiteVolumeBBFAlternatingRow Γ τ (rows actual n) α x
  have hp : finiteVolumeJetRowNorm Γ (fun n α x => planar n α x - regular n α x) κ ρ s ≤ _ := hplan
  have htor := (lastMode_reflectedChart_triangle Γ _ _ _ κ ρ s hs).trans (add_le_add hreg hex)
  exact physicalFullChart_le Γ planar regular finite κ ρ s hs hp htor

set_option backward.isDefEq.respectTransparency false in
/-- At the common physical scale, the actual ultraviolet logarithm
including its vacuum and diagonal compensation restarts on the sampled
retained grid. The incoming error against the same compensated planar
endpoint is uniform over the weights and their recorded exterior cutoffs. The endpoint
may use the packing supplied by the matched member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletSeed_with_spatialReserve_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {I : Type*} (K : Set NormalizedLiquidWeight) (weightOf : I → K)
    (family : I → DressedDispersionSourceFastFamily)
    (cutOf : I → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (constants : I → FirstStepFamilyConstants) (hi : ℝ)
    (hConstants : ∀ i, (constants i).ordinaryMass = C₁.ordinaryMass ∧
      (constants i).rowExponent = C₁.rowExponent ∧ (constants i).rowMass = C₁.rowMass ∧
      (constants i).externalExponent = C₁.externalExponent ∧
      (constants i).externalMass = C₁.externalMass)
    (r : ℝ) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.val = (constants w).scale ∧
      C₁.scale ≤ (cutOf w).cutoff.d.val ∧ (cutOf w).cutoff.d.val ≤ hi)
    (p extMass extRate : ℝ) (hp : 0 < p) (hExtMass : 0 < extMass) (hExtRate : 0 < extRate)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ extRate * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        extMass * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt hi ≤ p / 32)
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
    (hRegularCost : ∀ i, r * lastMode_ultravioletExteriorCost (constants i) *
      Real.sqrt (constants i).scale ≤ p / 128)
    (hPlanarCost : ∀ i, firstStepFamilyExternalCostConstant (constants i) (2 * Real.exp 1 * r) *
      Real.sqrt (constants i).scale ≤ p / 32) :
    ∃ (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
      LastModeSampledUVSpatialReserves C₁ p extRate rowRadius cD aB sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ (F.slice β).betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ (F.slice β).parameterRange)
      (Q : RGCoefficientSplitCertificate (F.slice β) β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ (F.slice β).tori), N ≤ T.scale →
    ∀ (w : I) {ι : Type*} (D : FirstStepFamilyData ι (constants w)), D.weights = (weightOf w).val.toLiquidHoneycombWeights →
    let cut := cutOf w
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = family w →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    (∀ k, D.externalMultiplier member k = firstStepFamilyPeriodicExternal
      cut.cutoff.weights cut.profile.toFun (2 * cut.cutoff.d.1) k) →
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y r out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
    s = setup.s0.val →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) a₁ c₁ ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      a₁ c₁ radius p₀ hsep hK).toJetKernel
    let compensated := coefficientRgCompensatedInitialInteraction bulk setup.s0.val setup.y
    ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), 2 * ρ * Real.sqrt s ≤ r →
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ∀ (hbulk : bulk.FiniteAt κ ρ s) (hcomp : compensated.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  let Ccol := 3 * Real.exp rowRadius * rowMass
  have hCcol : 0 < Ccol := by dsimp only [Ccol]; positivity
  have hcolumns (w : I) : LastModeMovingFastBounds (family w) rowRadius Ccol Cfast := by
    refine ⟨hrowRadius, hCcol, hCfast.le, ?_, ?_⟩
    · intro z wt n t support j f
      obtain ⟨hsum, hbound⟩ := hrow w z
      obtain ⟨hcol, hcost⟩ := firstStepFamilyBlackKernel_weightedL1_le support wt _ j
        rowRadius hrowRadius.le hsum
      exact ⟨hcol, hcost.trans (mul_le_mul_of_nonneg_left hbound (by positivity))⟩
    · intro z k hk
      exact hfast w z k (by simpa only [physicalMomentumFundamentalSquare, momentumSquare] using hk)
  obtain ⟨L, matching, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, hcompare⟩ :=
    lastMode_movingUltraviolet_physicalChartError_with_spatialReserve_diag F hHpos hexistence hparity
      K weightOf family cutOf C₁ constants hi hConstants r hr hcut p extMass extRate hp hExtMass hExtRate hpress hexterior
      hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
      rowRadius Ccol hrowRadius hCcol hcolumns sites hRegularCost hPlanarCost
  refine ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, ?_⟩
  filter_upwards [hcompare] with β hcompare
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
  obtain ⟨N, hcompare⟩ := hcompare hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN w ι D hw cut y hy₀ hy₁ hy₂ S member hF hbare hf hm d out
    log hlog htuple P setup p₀ s hs hscale hcenter hcoord hprofile packingScale packing a₁ c₁ radius
    hsep hK bulk compensated κ ρ hκ hρ hradius hweight hbulk hcomp Γ θ τ phase hτ hphase m grid
    chart U₀ W uvLog φ initialLog active project read decay
  let M := matching D.weights
  have hcutoff (q : ℝ × ℝ) : adaptedInfraredCutoff P 0 q = physicalDispersionAdaptedCutoff setup q := by
    unfold adaptedInfraredCutoff physicalDispersionAdaptedCutoff
    rw [show infraredScale P.shell 0 = setup.s0.val from hscale, map_smul, hcoord, hprofile]
    congr 1
    apply Prod.ext <;> simp [div_eq_mul_inv, mul_comm]
  obtain ⟨hbalanced, hreadout, _, _⟩ :=
    S.ultravioletSignedSameGridSeed_of_chart_and_summable hβ hξ P hcenter hcutoff
      hT cut r out grid κ ρ hρ hlog hτ
  refine ⟨hbalanced, hreadout, ?_⟩
  have hnorm := S.compensatedOuterChartNorm_eq_physicalError_of_seed Q packingScale packing D member
    sites p₀ a₁ c₁ radius hsep hK hT cut ⟨r, hr⟩ out κ ρ s hκ hρ hs hlog hτ hphase hbulk hcomp
  have herr := hcompare ξ hξ Q T hT hN w D hw y hy₀ hy₁ hy₂ S member hF hbare hf hm out
    hlog htuple p₀ κ ρ s hρ hs hradius hweight
  dsimp only at hnorm herr
  rw [lastMode_movingSignedKernel_eq_of_patchChoice Q L packingScale M packing D member r sites] at herr
  change ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤ _
  rw [hnorm]
  exact herr

set_option backward.isDefEq.respectTransparency false in
/-- At the common physical scale, the actual ultraviolet logarithm
including its vacuum and diagonal compensation restarts on the sampled
retained grid. The incoming error against the same compensated planar
endpoint is uniform over the weights and uses one radius. The endpoint
may use the packing supplied by the matched member
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletSeed_with_spatialReserve_atCutoff_diag
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (F : TemperatureIndexedFamily Ξ) (hHpos : 0 < F.shapeConstant)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (C₁ : FirstStepFamilyConstants)
    (r : ℝ) (hr : 0 < r)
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
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * extMass) * Real.sqrt C₁.scale ≤ p / 32)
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
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
      LastModeSampledUVSpatialReserves C₁ p extRate rowRadius cD aB sE ∧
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
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y r out →
    ∀ (P : AdaptedInfraredCutoffData),
    let setup := sourceFastSetup S.family S.member
    let p₀ := P.shell.p
    let s := infraredScale P.shell 0
    let hs := div_pos P.shell.dStar.property (by positivity : 0 < (2 : ℝ) ^ (0 : ℕ))
    s = setup.s0.val →
    (∀ ν, p₀ ν = physicalDispersionPointCoordinates setup ν) →
    (∀ q, P.A q = physicalDispersionCoordinateMap setup q) →
    (∀ q, P.shell.chi q = setup.chi q) →
    ∀ (packingScale : ℕ+) (packing : Dimers.PlaneHoneycombMatching)
      (a₁ c₁ radius : {x : ℝ // 0 < x})
      (hsep : ∀ ν ν', ν ≠ ν' → 2 * radius.val < momentumTorusDistance (p₀ ν) (p₀ ν'))
      (hK : anchoredKernelNorm
        (movingFirstStepSignedKernel Q D packingScale packing 1 sites member) a₁ c₁ ≠ ⊤),
    let bulk := (movingFirstStepPhysicalInteraction Q packingScale packing D member sites
      a₁ c₁ radius p₀ hsep hK).toJetKernel
    let compensated := coefficientRgCompensatedInitialInteraction bulk setup.s0.val setup.y
    ∀ (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ), 2 * ρ * Real.sqrt s ≤ r →
      κ * Real.sqrt s ≤ min (min cD (sE / 2)) aB →
    ∀ (hbulk : bulk.FiniteAt κ ρ s) (hcomp : compensated.FiniteAt κ ρ s),
    let Γ := torusFirstStepModePeriodLattice T
    let θ := (torusFirstStepOrientationCharacter y)⁻¹
    let τ := finiteVolumeBBFFlavorTwist p₀ θ
    let phase (n : ℕ) (α : Fin (n + 2) → JetLeg) (i : Fin (n + 1)) :=
      (if (α i.succ).1.val % 2 = 0 then (τ (infraredLabelFlavor (α i.succ).1))⁻¹
        else τ (infraredLabelFlavor (α i.succ).1) : AddChar HexCoord ℂ).compAddMonoidHom Γ.subtype
    ∀ (hτ : ∀ ν z, ‖τ ν z‖ = 1) (hphase : ∀ n α i x, ‖phase n α i x‖ = 1)
      {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid Γ),
    let chart := S.ultravioletSignedSameGridChart β ξ hT cut r out p₀ κ ρ s hρ hs
    let U₀ := witnessGridChartAlternating Γ τ hτ κ ρ s hρ hs
      (chart + lastMode_compensatingChart Γ τ κ ρ s setup)
    let W := ∑' j, log j
    let uvLog := grassmannScalarPart d W
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p₀
    let initialLog :=
      ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ) (W - uvLog • 1) +
        bilinearForm m (Matrix.diagonal fun i =>
          witnessMovingCompensatingJet setup (torusFirstStepActualModeMomentum y (grid i).2⁻¹))
    let active := Finset.univ.filter (fun i =>
      adaptedInfraredCutoff P 0 (finiteVolumeBBFGridMomentum Γ τ (grid i)) ≠ 0)
    let project := ExteriorAlgebra.map (finiteVolumeActiveModeProjection active)
    let read := finiteVolumeBBFGridChartPolynomial Γ p₀ τ grid κ ρ s
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, H⟩ :=
    lastMode_sampledUltravioletSeed_with_spatialReserve_diag F hHpos hexistence hparity K id family cutOf C₁ (fun _ => C₁) C₁.scale
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) r hr
      (fun w => ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2, (hcut w).2.2.ge, (hcut w).2.2.le⟩)
      p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
      sites (fun _ => hRegularCost) (fun _ => hPlanarCost)
  refine ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, ?_⟩
  filter_upwards [H] with β H
  intro hb
  obtain ⟨N, hN⟩ := H hb
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hsize w ι D hw cut y hy₀ hy₁ hy₂ S m hF hbare hfast _hd hExt d out
  exact hN ξ hξ Q T hT hsize w D hw y hy₀ hy₁ hy₂ S m hF hbare hfast hExt out

set_option backward.isDefEq.respectTransparency false in
/-- Use one signed moving first integration for the ordinary trim, the
enlarged trim and the physical ultraviolet seed. The exact compensated
kernel is the member's supplied initial interaction. The constants and
thresholds precede the matched exponent, weight and finite character (Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledUltravioletAndTrims_with_spatialReserve_diag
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
    ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable (F.slice β) β ξ hT S.family S.member cut y MP.c.val out →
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
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * (F.slice β).shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - V.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min (F.slice β).cstar (18 * (F.slice β).shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨aTrim, rate, hrate, hReserveTrim, htrim⟩ :=
    lastMode_sampledMemberInitialTrims_with_spatialReserve_atCutoff_diag F hexistence hparity p hp C₁ activity hPlanarCost
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, ha, hcD, hC, hc, haB, hcB, hBB, hbB,
    hB, hb, hη, hsE, hReserve, huv⟩ := lastMode_sampledUltravioletSeed_with_spatialReserve_atCutoff_diag F hHpos hexistence hparity K family cutOf C₁ activity.val activity.property hcut p extMass extRate
      hp hExtMass hExtRate hpress hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass
      hfast hrow sites hRegularCost hPlanarCost
  refine ⟨aTrim, rate, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, hrate,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, hReserveTrim, ?_⟩
  intro MP hActivity
  subst activity
  intro Cflow Cvac hCalc hCalcVac hκVac ε hρε hρVac sMin sMax ηTrim
    hsMin hsMax hηTrim hRate hDegree hReserve
  filter_upwards [huv, htrim Cflow Cvac hCalc hCalcVac hκVac ε hρε hρVac MP
    sMin sMax ηTrim hsMin hsMax hηTrim hRate hDegree hReserve] with β huv htrim
  intro hβ
  have hFshape : 0 < F.shapeConstant := lt_of_lt_of_le (F.slice β).shapeConstant_pos (F.shapeConstant_bound β hβ)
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

end

end TiltedIsing.Impl.RG.Weak51

