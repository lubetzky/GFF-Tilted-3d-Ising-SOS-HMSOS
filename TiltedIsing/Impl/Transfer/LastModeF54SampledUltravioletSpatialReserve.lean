-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalSeed
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletExceptionalSpatialReserve
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPlanarSpatialReserve
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalFullChart
import all TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalSeed
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowConvergence
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedChartComparison
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedShellBound
import TiltedIsing.Impl.RG.FirstStepFamilyRows
import Mathlib.Tactic

/-! # The sampled ultraviolet readout with its spatial reserves -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers Grassmann Filter
open scoped Classical ENNReal Topology ComplexConjugate FirstSourceGaussianBanach

/-- The spatial rates used in the regular, periodic planar and exceptional
ultraviolet comparisons, including the exact cutoff dependence. -/
@[expose] def LastModeSampledUVSpatialReserves
    (Cf : FirstStepFamilyConstants) (p extRate rowRadius cD aB sE : ℝ) : Prop :=
  (∀ s η : ℝ, s ≤ 1 → 0 ≤ η → 4 * η * Real.sqrt s ≤ Cf.rowExponent →
    2 * η * Real.sqrt s ≤ Cf.externalExponent → 128 * η ≤ p → η * Real.sqrt s ≤ cD) ∧
  aB = lastMode_planarSpatialReserve p Cf / 2 ∧
  sE = min (min 1 (extRate * Real.sqrt Cf.scale / 2) / 2) (min (rowRadius / 2) (p / 192))

/-- Numerical reserves at the selected scale, in physical first-step
units. The pressure and exterior rate may be chosen before that step. -/
structure LastModeSampledSpatialBudget
    (Cf : FirstStepFamilyConstants) (p extRate rowRadius s κ : ℝ) : Prop where
  scale_le_one : s ≤ 1
  exponent_nonneg : 0 ≤ κ
  row : 16 * κ * Real.sqrt s ≤ Cf.rowExponent
  exterior : 16 * κ * Real.sqrt s ≤ Cf.externalExponent
  fast : 2 * κ * Real.sqrt s ≤ rowRadius
  cutoff : 4 * κ * Real.sqrt s ≤ extRate * Real.sqrt Cf.scale
  exponent_le : 16 * κ ≤ 1
  pressure : 384 * κ ≤ p

/-- The same spatial exponent fits the physical ultraviolet comparison
and the two initial trims. -/
theorem LastModeSampledUVSpatialReserves.spatialCap_le
    {Cf : FirstStepFamilyConstants} {p extRate rowRadius cD aB sE aTrim s κ : ℝ}
    (h : LastModeSampledUVSpatialReserves Cf p extRate rowRadius cD aB sE)
    (hTrim : aTrim = lastMode_planarSpatialReserve p Cf) (hs : 0 < s)
    (budget : LastModeSampledSpatialBudget Cf p extRate rowRadius s κ) :
    κ ≤ min (aTrim / (4 * Real.sqrt s)) (2 * min (min cD (sE / 2)) aB / Real.sqrt s) := by
  obtain ⟨hRegular, hPlanar, hExceptional⟩ := h
  have hu : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hu₁ : Real.sqrt s ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt budget.scale_le_one
  have hk : 0 ≤ κ * Real.sqrt s := mul_nonneg budget.exponent_nonneg hu.le
  have hk₁ := mul_le_of_le_one_right budget.exponent_nonneg hu₁
  have hPlanarFloor : 4 * κ * Real.sqrt s ≤ lastMode_planarSpatialReserve p Cf := by
    unfold lastMode_planarSpatialReserve
    apply (le_div_iff₀ two_pos).2
    apply le_min
    · apply (le_div_iff₀ two_pos).2
      exact le_min (by linarith only [budget.row])
        (le_min (by linarith only [budget.exterior]) (by linarith only [hk₁, budget.exponent_le]))
    · exact le_min (by linarith only [hk₁, budget.pressure])
        (by linarith only [hk₁, budget.exponent_le, hk])
  have hRegularFloor := hRegular s (κ / 2) budget.scale_le_one
    (div_nonneg budget.exponent_nonneg two_pos.le) (by linarith only [budget.row, hk])
    (by linarith only [budget.exterior, hk])
    (by linarith only [budget.exponent_nonneg, budget.pressure])
  have hExceptionalFloor : κ * Real.sqrt s ≤ sE := by
    rw [hExceptional]
    apply le_min
    · apply (le_div_iff₀ two_pos).2
      exact le_min (by linarith only [hk₁, budget.exponent_le]) (by linarith only [budget.cutoff])
    · exact le_min (by linarith only [budget.fast]) (by linarith only [hk₁, budget.pressure, hk])
  refine le_min ((le_div_iff₀ (mul_pos (by norm_num) hu)).2 ?_) ((le_div_iff₀ hu).2 ?_)
  · rw [hTrim]
    linarith only [hPlanarFloor]
  · have hPlanarFloor' : (κ / 2) * Real.sqrt s ≤ aB := by
      rw [hPlanar]
      linarith only [hPlanarFloor, hk]
    have hFloor : (κ / 2) * Real.sqrt s ≤ min (min cD (sE / 2)) aB :=
      le_min (le_min hRegularFloor (by linarith only [hExceptionalFloor])) hPlanarFloor'
    linarith only [hFloor]

set_option backward.isDefEq.respectTransparency false in
/-- The actual ultraviolet logarithm and the full periodized signed planar
kernel differ by the regular, omitted planar, and exceptional torus errors.
The radius and each bound are common over the weights and eligible members.
The size threshold depends only on temperature after the common class is fixed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
Each witness uses its recorded exterior radius. -/
theorem lastMode_movingUltraviolet_physicalChartError_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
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
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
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
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
    let Γ := torusFirstStepModePeriodLattice T
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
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
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hReserveRegular, hregular⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_with_scaledReserve A hexistence hparity
      p hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hReserveExceptional, hexceptional⟩ :=
    lastMode_movingUltraviolet_physicalExceptionalChartError_with_spatialReserve A hexistence hparity
      K weightOf family cutOf C₁.scale hi r C₁.scale_pos hr
      (fun i => ⟨(hcut i).1, (hcut i).2.1, (hcut i).2.2.2.1, (hcut i).2.2.2.2⟩) p extMass extRate hp hExtMass hExtRate hpress
      hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  obtain ⟨aB, cB, BB, bB, haB, hcB, hBB, hbB, hReservePlanar, hplan⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_with_spatialReserve
      A hexistence hparity p hp C₁ ⟨r, hr⟩
  obtain ⟨_, _, _, _, _, _, hsum⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity p hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ⟨hReserveRegular, hReservePlanar, hReserveExceptional⟩, ?_⟩
  filter_upwards [hregular, hexceptional, hplan, hsum] with β hregular hexceptional hplan hsum
  intro hβ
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
  let Regular (m : ℕ) := {P : Fin (m + 1) → TorusFirstTreesSmallPattern A T //
    ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)}
  let coeff (U : Finset (Fin (2 * d))) := ∑' m : ℕ, ∑' P : Regular m,
    lastMode_regularBulkFibreCoordinate Q L M
      (fun j => A.planarLift T hT (P.val j).val (P.val j).property)
      (fun j => torusFirstTrees_canonicalLift_injective A T hT (P.val j))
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
theorem lastMode_sampledUltravioletSeed_with_spatialReserve
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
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
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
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
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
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
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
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
    lastMode_movingUltraviolet_physicalChartError_with_spatialReserve A hexistence hparity
      K weightOf family cutOf C₁ constants hi hConstants r hr hcut p extMass extRate hp hExtMass hExtRate hpress hexterior
      hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
      rowRadius Ccol hrowRadius hCcol hcolumns sites hRegularCost hPlanarCost
  refine ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, ?_⟩
  filter_upwards [hcompare] with β hcompare
  intro hβ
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
theorem lastMode_sampledUltravioletSeed_with_spatialReserve_atCutoff
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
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
    let log := S.ultravioletSiteLog β ξ hT cut r out
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y r out →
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
    let decay := Real.exp (-a * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant)))
    WitnessGridChartBalanced U₀ ∧
      project (NormedSpace.exp initialLog) = project (IsNilpotent.exp (read U₀)) ∧
      ENNReal.ofReal ‖U₀ - compensated.periodizedChart Γ phase hphase κ ρ s hκ hρ hs hcomp‖ ≤
      ENNReal.ofReal ((s ^ 2)⁻¹ *
        (Real.exp (-cB * Real.sqrt ((T.scale : ℝ) / (6 * A.shapeConstant))) *
          (BB * Real.exp (-bB * Real.rpow β (2 / 5))))) +
      (ENNReal.ofReal ((s ^ 2)⁻¹ * (C * Real.exp (-c * Real.rpow β (2 / 5)) * decay))
      + ENNReal.ofReal ((s ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)))))) := by
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, hReserve, H⟩ :=
    lastMode_sampledUltravioletSeed_with_spatialReserve
      A hexistence hparity K id family cutOf C₁ (fun _ => C₁) C₁.scale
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
theorem lastMode_sampledUltravioletAndTrims_with_spatialReserve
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
  obtain ⟨aTrim, rate, hrate, hReserveTrim, htrim⟩ :=
    lastMode_sampledMemberInitialTrims_with_spatialReserve_atCutoff A hexistence hparity p hp C₁ activity hPlanarCost
  obtain ⟨a, cD, C, c, aB, cB, BB, bB, B, b, η, sE, ha, hcD, hC, hc, haB, hcB, hBB, hbB,
    hB, hb, hη, hsE, hReserve, huv⟩ := lastMode_sampledUltravioletSeed_with_spatialReserve_atCutoff
      A hexistence hparity K family cutOf C₁ activity.val activity.property hcut p extMass extRate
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
/-- Apply both first-step trims and the signed ultraviolet comparison
to the member's exact compensated input. The scalar is the planar vacuum
at that input. The error is written in the units of the sampled restart
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). With twice the required
spatial rate available, the size cutoff at each temperature absorbs
the comparison's temperature dependence. -/
theorem lastMode_sampledUltravioletReadout_with_spatialReserve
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
          2 * uvRate ≤ min (min cB a / Real.sqrt (6 * A.shapeConstant * sMax))
            ((2 * η * min A.cstar (18 * A.shapeConstant)⁻¹) / Real.sqrt sMax)) →
        uvRate ≤ min (min cB a / Real.sqrt (6 * A.shapeConstant * sMax))
          ((2 * η * min A.cstar (18 * A.shapeConstant)⁻¹) / Real.sqrt sMax) →
        (sMin ^ 2)⁻¹ * (BB + C + B) ≤ amplitude * MP.Cd →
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
    let out := torusFirstStepImageSiteEquiv T
    let log := S.ultravioletSiteLog β ξ hT cut MP.c.val out
    (∀ U, Summable (fun k => ‖(monomialBasis (torusFirstStepSiteCount T)).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable A β ξ hT S.family S.member cut y MP.c.val out →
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
    lastMode_sampledUltravioletAndTrims_with_spatialReserve A hexistence hparity K family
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
  obtain ⟨N, huv⟩ := huv hβ
  have hEx : 0 ≤ 2 * η * min A.cstar (18 * A.shapeConstant)⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) hη.le)
      (le_min A.cstar_pos.le (inv_nonneg.mpr (mul_nonneg (by norm_num) A.shapeConstant_pos.le)))
  obtain ⟨Nnative, hNnative⟩ := lastMode_sampledUvError_nativeCutoff A.shapeConstant_pos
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
  exact hNnative T.scale ((le_max_right _ _).trans hN) hNreal s hsmin hsmax

end TiltedIsing.Impl.Transfer
