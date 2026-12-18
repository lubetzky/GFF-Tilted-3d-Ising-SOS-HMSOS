-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalChartComparison
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPlanarChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalRegularChart
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalExceptionalChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletBulkRowConvergence
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedChartComparison
import Mathlib.Tactic

/-! # Comparison of the actual moving logarithm with the full planar image -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal Topology FirstSourceGaussianBanach

private theorem physicalFullChart_le
    (Γ : AddSubgroup HexCoord) [Fintype (HexCoord ⧸ Γ)]
    (planar regular actual : FiniteVolumeJetRows Γ) (κ ρ s : ℝ) (hs : 0 < s)
    {P T : ℝ≥0∞}
    (hplan : finiteVolumeJetRowNorm Γ (fun n α x => planar n α x - regular n α x) κ ρ s ≤ P)
    (htorus : finiteVolumeJetRowNorm Γ (fun n α x => actual n α x - regular n α x) κ ρ s ≤ T) :
    finiteVolumeJetRowNorm Γ (fun n α x => planar n α x - actual n α x) κ ρ s ≤ P + T := by
  refine (lastMode_reflectedChart_triangle Γ planar regular actual κ ρ s hs).trans ?_
  rw [add_comm P T]
  refine add_le_add ?_ hplan
  simpa only [finiteVolumeJetRowNorm, norm_sub_rev] using htorus

set_option backward.isDefEq.respectTransparency false in
/-- Compare the actual first-step logarithm in the original character
with the full physical planar image at the same radius. The error
accounts for regular winding, the exceptional torus terms, and the
omitted planar terms (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalChartError_of_matchedMember
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] (A : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (F : DressedDispersionSourceFastFamily)
    {ι : Type*} {C₁ : FirstStepFamilyConstants} (D : FirstStepFamilyData ι C₁)
    (sites : ℕ ≃ HexCoord) (r : ℝ) (hr : 0 < r)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤
      freeDimerPressure D.weights / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ freeDimerPressure D.weights / 32) :
    ∃ (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (a cD C c dmax aB cB BB bB : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧ 0 < dmax ∧
      witnessMovingFatCutoffCap (freeDimerPressure D.weights) r ≤ dmax ∧
        0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
    ∀ (cut : TorusFirstStepCutoff), cut.profile = firstParametersProfile →
      D.weights = cut.cutoff.weights → cut.cutoff.d.1 ≤ dmax →
    ∃ (B b η sE : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
    ∀ (S : LastModeMovingCoordinates T y) (member : ι), S.family = F →
    (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
    (∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement S.family S.member x) →
    C₁.scale = cut.cutoff.d.1 →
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
  obtain ⟨L, M, a, cD, C, c, dmax, ha, hcD, hC, hc, hdmax, hcap, htorus⟩ :=
    lastMode_movingUltraviolet_physicalChartError_to_regularBulk_of_matchedMember
      A hexistence hparity F D sites r hr hRegularCost hPlanarCost
  obtain ⟨aB, cB, BB, bB, haB, hcB, hBB, hbB, hplan⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_of_externalInputs
      A hexistence hparity D ⟨r, hr⟩ hPlanarCost
  refine ⟨L, M, a, cD, C, c, dmax, aB, cB, BB, bB,
    ha, hcD, hC, hc, hdmax, hcap, haB, hcB, hBB, hbB, ?_⟩
  intro cut hprofile hw hcut
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, htorus⟩ := htorus cut hprofile hw hcut
  refine ⟨B, b, η, sE, hB, hb, hη, hsE, ?_⟩
  have hsum := lastMode_movingBulkRow_summable_of_smallScale_and_externalInputs
    A hexistence hparity D r hr.le hPlanarCost
  filter_upwards [htorus, hplan, hsum] with β htorus hplan hsum
  intro hβ
  obtain ⟨N, htorus⟩ := htorus hβ
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hN y hy₀ hy₁ hy₂ S member hF hbare hf hd hm d out
    log hlog htuple Γ x decay actual colours v nsite fourier rB rW weight
    p₀ κ ρ s hρ hs hradius hweight τ rows planar
  have hτ (w : Fin 2) (z : HexCoord) : ‖τ w z‖ = 1 := by
    change ‖finiteVolumeJetChargeCharacter (jetBlackLabel w) (p₀ w) z *
      (torusFirstStepOrientationCharacter y)⁻¹ z‖ = 1
    rw [norm_mul, AddChar.inv_apply', norm_inv, torusFirstStepOrientationCharacter_norm, inv_one,
      mul_one]
    exact Complex.norm_exp_I_mul_ofReal _
  have htor := htorus ξ hξ Q T hT hN y hy₀ hy₁ hy₂ S member hF hbare hf hd hm out hlog htuple
    τ hτ κ ρ s hρ hs hradius (hweight.trans (min_le_left _ _))
  have hplan := hplan L M hβ ξ hξ Q member sites T hT y p₀ cut out
    (hsum L M hβ ξ hξ Q member sites T hT y) κ ρ s hρ hs hradius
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
  have ht : finiteVolumeJetRowNorm Γ (fun n α x => finite n α x - regular n α x) κ ρ s ≤ _ := htor
  exact physicalFullChart_le Γ planar regular finite κ ρ s hs hp ht

set_option backward.isDefEq.respectTransparency false in
/-- The actual ultraviolet logarithm and the full periodized signed planar
kernel differ by the regular, omitted planar, and exceptional torus errors.
The radius and each bound are common over the weights and eligible members.
The size threshold depends only on temperature after the common class is fixed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]).
Each witness uses its recorded exterior radius. -/
theorem lastMode_movingUltraviolet_physicalChartError_uniform_of_cutoffInterval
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
  obtain ⟨L, matching, a, cD, C, c, ha, hcD, hC, hc, hregular⟩ :=
    lastMode_movingUltraviolet_physicalRegularChartError_uniform_of_cutoffFloor A hexistence hparity
      p hp C₁ a₀ C₀ Cfast ha₀ hC₀ sites r hr
  obtain ⟨B, b, η, sE, hB, hb, hη, hsE, hexceptional⟩ :=
    lastMode_movingUltraviolet_physicalExceptionalChartError_uniform_of_cutoffInterval A hexistence hparity
      K weightOf family cutOf C₁.scale hi r C₁.scale_pos hr
      (fun i => ⟨(hcut i).1, (hcut i).2.1, (hcut i).2.2.2.1, (hcut i).2.2.2.2⟩) p extMass extRate hp hExtMass hExtRate hpress
      hexterior hmargin Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  obtain ⟨aB, cB, BB, bB, haB, hcB, hBB, hbB, hplan⟩ :=
    lastMode_movingUltraviolet_physicalPlanarChartError_uniform_of_cutoffFloor
      A hexistence hparity p hp C₁ ⟨r, hr⟩
  obtain ⟨_, _, _, _, _, _, hsum⟩ :=
    lastMode_movingPhysicalBulkRow_outputCollisionTail_uniform_of_cutoffFloor
      A hexistence hparity p hp C₁ r hr.le
  refine ⟨L, matching, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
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
/-- The actual ultraviolet logarithm and the full periodized signed planar
kernel differ by the regular, omitted planar, and exceptional torus errors.
The radius and each bound are common over the weights and eligible members.
The size threshold depends only on temperature after the common class is fixed
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalChartError_uniform_of_compactCharts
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
    (a₀ C₀ : ℝ) (ha₀ : 0 < a₀) (hC₀ : 0 < C₀)
    (hfastBounds : ∀ w, LastModeMovingFastBounds (family w) a₀ C₀ Cfast)
    (sites : ℕ ≃ HexCoord)
    (hRegularCost : r * lastMode_ultravioletExteriorCost C₁ * Real.sqrt C₁.scale ≤ p / 128)
    (hPlanarCost : firstStepFamilyExternalCostConstant C₁ (2 * Real.exp 1 * r) *
      Real.sqrt C₁.scale ≤ p / 32) :
    ∃ (L : ℕ+) (matching : LiquidHoneycombWeights → Dimers.PlaneHoneycombMatching)
      (a cD C c aB cB BB bB B b η sE : ℝ),
      0 < a ∧ 0 < cD ∧ 0 < C ∧ 0 < c ∧
      0 < aB ∧ 0 < cB ∧ 0 < BB ∧ 0 < bB ∧
      0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < sE ∧
    ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ A.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ A.parameterRange)
      (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
      (T : RGTorusShape) (hT : T ∈ A.tori), N ≤ T.scale →
    ∀ (w : K) {ι : Type*} (D : FirstStepFamilyData ι C₁), D.weights = w.val.toLiquidHoneycombWeights →
    let cut := cutOf w
    let M := matching D.weights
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
  obtain ⟨L, M, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, H⟩ :=
    lastMode_movingUltraviolet_physicalChartError_uniform_of_cutoffInterval
      A hexistence hparity K id family cutOf C₁ (fun _ => C₁) C₁.scale
      (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) r hr
      (fun w => ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2, (hcut w).2.2.ge, (hcut w).2.2.le⟩)
      p extMass extRate hp hExtMass hExtRate hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow a₀ C₀ ha₀ hC₀ hfastBounds
      sites (fun _ => hRegularCost) (fun _ => hPlanarCost)
  refine ⟨L, M, a, cD, C, c, aB, cB, BB, bB, B, b, η, sE,
    ha, hcD, hC, hc, haB, hcB, hBB, hbB, hB, hb, hη, hsE, ?_⟩
  filter_upwards [H] with β H
  intro hb
  obtain ⟨N, hN⟩ := H hb
  refine ⟨N, ?_⟩
  intro ξ hξ Q T hT hsize w ι D hw cut matching y hy₀ hy₁ hy₂ S m hF hbare hfast _hd hExt d out
  exact hN ξ hξ Q T hT hsize w D hw y hy₀ hy₁ hy₂ S m hF hbare hfast hExt out

end TiltedIsing.Impl.Transfer
