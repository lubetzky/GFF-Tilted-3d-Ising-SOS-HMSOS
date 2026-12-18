-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTorusRegularError
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalChartError
import Mathlib.Tactic
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularBalance

/-! # The exceptional ultraviolet error in the physical shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann Dimers Filter
open scoped Classical ENNReal FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem lastMode_movingUltraviolet_physicalExceptionalChartError_of_weightedLog

    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {ξ : Ξ} {T : RGTorusShape} (hT : T ∈ D.tori)
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (B b η s : ℝ) (hr : 0 < r) :
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    let factor (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
      Real.sqrt (lastModeOutputDiameter (torusFirstStepModePeriodLattice T)
        (fun j => -torusFirstStepModeQuotientEquiv T (out j).1) U))
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ≥0∞)⁻¹ *
      (∑ U : Finset (Fin (2 * d)), if 2 ≤ U.card then ENNReal.ofReal (factor U *
        ‖(monomialBasis d).coord U (∑' k, log k) - regular U‖) else 0) ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) →
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let b₀ j := (out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if b₀ j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows b₀ x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  intro a log G X regular factor₀ hbound hlog
    τ hτ κ ρ scale hρ hscale hradius hweight Λ b₀ x v nsite fourier rB rW weight rows actual
  let balanced (U : Finset (Fin (2 * d))) :=
    (U.filter (fun j => b₀ j = true)).card = (U.filter (fun j => b₀ j = false)).card
  have hbal (U : Finset (Fin (2 * d))) (hU : actual U ≠ 0) : balanced U := by
    by_contra hn
    apply hU
    let coord : Algebra d →L[ℂ] ℂ := (monomialBasis d).coord U |>.toContinuousLinearMap
    change coord (∑' k, log k) = 0
    rw [coord.map_tsum (firstSourceExternal_norm_summable_of_coordinates log hlog).of_norm]
    have hz (k : ℕ) : coord (log k) = 0 := by
      by_contra hk
      exact hn (S.ultravioletLogCoefficient_colourBalanced β ξ hT cut r out k U hk)
    simp only [hz, tsum_zero]
  have hreg (U : Finset (Fin (2 * d))) :
      (if (U.filter (fun j => (out j).2 = true)).card =
          (U.filter (fun j => (out j).2 = false)).card then regular U else 0) = regular U := by
    split_ifs with h
    · rfl
    · symm
      have hz (m : ℕ) (P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
          ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)}) :
          (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) = 0 := by
        by_contra hn
        apply h
        simp only [X] at hn
        exact lastMode_movingUltraviolet_tuple_colourBalanced S β ξ hT cut r out
          (fun j => (P.val j).val) U hn
      simp only [regular, hz, zero_div, tsum_zero]
  have hchart := lastMode_movingUltravioletPhysicalChartError_le T y cut out actual regular
    r κ ρ scale (s / 2) hr hρ hscale hradius hweight hbal τ hτ
  dsimp only at hchart
  simp only [hreg] at hchart
  refine hchart.trans ?_
  let factor (U : Finset (Fin (2 * d))) := Real.exp ((s / 2) *
    Real.sqrt (lastModeOutputDiameter Λ x U))
  let err U := actual U - regular U
  let V := Fintype.card (HexCoord ⧸ Λ)
  let mass := ∑ U, if 2 ≤ U.card then ENNReal.ofReal (factor U * ‖err U‖) else 0
  have hVL : V = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) :=
    (Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv).symm
  have hmass : (V : ℝ≥0∞)⁻¹ * mass ≤
      ENNReal.ofReal (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ)))) := by
    rw [hVL]
    exact hbound
  change ENNReal.ofReal ((scale ^ 2)⁻¹) * ((V : ℝ≥0∞)⁻¹ * mass) ≤ _
  exact (mul_le_mul_of_nonneg_left hmass bot_le).trans_eq
    (ENNReal.ofReal_mul (by positivity : 0 ≤ (scale ^ 2)⁻¹)).symm

set_option backward.isDefEq.respectTransparency false in
/-- At the physical character, the exceptional torus tuples contribute
an exponentially small error. The representative radius and the diameter
reserve absorb the engineering weights of the chart norm (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingUltraviolet_physicalExceptionalChartError_of_externalInputs
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (w : LiquidHoneycombWeights) (r : ℝ) (hr : 0 < r) :
    ∃ dmax > 0, witnessMovingFatCutoffCap (freeDimerPressure w) r ≤ dmax ∧
    ∀ (cut : TorusFirstStepCutoff),
      cut.cutoff.weights = w → cut.profile = firstParametersProfile →
      cut.cutoff.d.1 ≤ dmax → ∀ (F : DressedDispersionSourceFastFamily),
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      ∀ (S : LastModeMovingCoordinates T y), S.family = F →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT w y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y r out →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let b₀ j := (out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if b₀ j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows b₀ x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  obtain ⟨dmax, hdmax, hcap, hbound⟩ :=
    lastMode_movingTorusRegularError_of_externalInputs D hexistence hparity w r hr.le
  refine ⟨dmax, hdmax, hcap, ?_⟩
  intro cut hw hprofile hcut F
  obtain ⟨B, b, η, s, hB, hb, hη, hs, hbound⟩ := hbound cut hw hprofile hcut F
  refine ⟨B, b, η, s, hB, hb, hη, hs, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare d out a log G X regular hlog htuple
    τ hτ κ ρ scale hρ hscale hradius hweight Λ b₀ x v nsite fourier rB rW weight rows actual
  have hmass := hbound ξ hξ T hT hN y hy₀ hy₁ hy₂ S hSF hbare out hlog htuple
  rw [← hw] at hmass
  dsimp only [regular, X]
  rw [← hw]
  exact lastMode_movingUltraviolet_physicalExceptionalChartError_of_weightedLog hT S cut r out B b η s hr
    hmass hlog τ hτ κ ρ scale hρ hscale hradius hweight

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional physical chart error has one temperature
threshold and torus-size cutoff over all indexed physical cutoff witnesses. -/
theorem lastMode_movingUltraviolet_physicalExceptionalChartError_uniform_of_cutoffInterval
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    {ι : Type*} (K : Set NormalizedLiquidWeight) (weightOf : ι → K)
    (family : ι → DressedDispersionSourceFastFamily)
    (cutOf : ι → TorusFirstStepCutoff) (lo hi r : ℝ) (hlo : 0 < lo) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = (weightOf w).val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ lo ≤ (cutOf w).cutoff.d.val ∧
      (cutOf w).cutoff.d.val ≤ hi)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt hi ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : ι) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y r out →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let b₀ j := (out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if b₀ j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows b₀ x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  obtain ⟨B, rate, η, s, hB, hrate, hη, hs, hbound⟩ :=
    lastMode_movingTorusRegularError_uniform_of_cutoffInterval D hexistence hparity
      K weightOf family cutOf lo hi r hlo hr.le hcut p M b hp hM hb hpress hexterior hmargin
      Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow
  refine ⟨B, rate, η, s, hB, hrate, hη, hs, ?_⟩
  filter_upwards [hbound] with β hbound
  intro hβ
  obtain ⟨N, hbound⟩ := hbound hβ
  refine ⟨N, ?_⟩
  intro ξ hξ T hT hN w y hy₀ hy₁ hy₂ cut S hSF hbare d' out a log G X regular hlog htuple
    τ hτ κ ρ scale hρ hscale hradius hweight Λ b₀ x v nsite fourier rB rW weight rows actual
  have hmass := hbound ξ hξ T hT hN w y hy₀ hy₁ hy₂ S hSF hbare out hlog htuple
  exact lastMode_movingUltraviolet_physicalExceptionalChartError_of_weightedLog hT S cut r out B rate η s hr
    hmass hlog τ hτ κ ρ scale hρ hscale hradius hweight

/-- The exceptional physical chart error has one temperature
threshold and torus-size cutoff across the chosen weight family. -/
theorem lastMode_movingUltraviolet_physicalExceptionalChartError_uniform_of_compactCharts
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (K : Set NormalizedLiquidWeight)
    (family : K → DressedDispersionSourceFastFamily)
    (cutOf : K → TorusFirstStepCutoff) (d r : ℝ) (hd : 0 < d) (hr : 0 < r)
    (hcut : ∀ w, (cutOf w).cutoff.weights = w.val.toLiquidHoneycombWeights ∧
      (cutOf w).profile = firstParametersProfile ∧ (cutOf w).cutoff.d.1 = d)
    (p M b : ℝ) (hp : 0 < p) (hM : 0 < M) (hb : 0 < b)
    (hpress : ∀ w ∈ K, p ≤ freeDimerPressure w.toLiquidHoneycombWeights)
    (hexterior : ∀ (w : NormalizedLiquidWeight), w ∈ K → ∀ (r : ℝ), 0 < r → r ≤ 1 →
      ∀ (j : Fin 2) (a : ℝ), a ≤ b * Real.sqrt r / 2 →
      Summable (fun x => firstIntegrationSpatialWeight a x *
        ‖firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j x‖) ∧
      firstIntegrationExternalWeightedL1 a
        (firstIntegrationExternalKernel w.toLiquidHoneycombWeights firstParametersProfile.toFun r j) ≤
        M * r ^ (j : ℕ))
    (hmargin : r * Real.exp 1 * (3 * Real.exp 1 * M) * Real.sqrt d ≤ p / 32)
    (Cfast rowRadius rowMass : ℝ) (hCfast : 0 < Cfast) (hrowRadius : 0 < rowRadius)
    (hrowMass : 0 < rowMass)
    (hfast : ∀ w z, ∀ k ∈ momentumSquare,
      ‖movingFastCovarianceSymbol (sourceFastSetup (family w) z) k‖ ≤ Cfast)
    (hrow : ∀ w z,
      Summable (fun x => firstIntegrationSpatialWeight rowRadius x *
        ‖dressedSourceFastSpatialMatrixElement (family w) z x‖) ∧
      firstStepPlanarWeightedNorm rowRadius (dressedSourceFastSpatialMatrixElement (family w) z) ≤
        rowMass) :
    ∃ (B b η s : ℝ), 0 < B ∧ 0 < b ∧ 0 < η ∧ 0 < s ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
      ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori), N ≤ T.scale →
      ∀ (w : K) (y : Fin 3 → ℂ), y 0 = 1 → ‖y 1‖ = 1 → ‖y 2‖ = 1 →
      let cut := cutOf w
      ∀ (S : LastModeMovingCoordinates T y), S.family = family w →
        (sourceFastSetup S.family S.member).mu = kasteleynSymbol cut.cutoff.weights →
      ∀ {d : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis)),
    let a := min D.cstar (18 * D.shapeConstant)⁻¹
    let log := S.ultravioletSiteLog β ξ hT cut r out
    let G := witnessMovingPhysicalSiteCovariance T S.family S.member y
    let X P := witnessOrdinaryCoef D β ξ hT cut.cutoff.weights y P • witnessPatternInput cut y r out P
    let regular (U : Finset (Fin (2 * d))) :=
      ∑' m : ℕ, ∑' P : {P : Fin (m + 1) → TorusFirstTreesSmallPattern D T //
        ∀ j, (rgTorusPatternSize (P j).val : ℝ) < (18 * D.shapeConstant)⁻¹ * (T.scale : ℝ)},
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun j => X (P.val j).val)) /
          ((m + 1).factorial : ℂ)
    (∀ U, Summable (fun k => ‖(monomialBasis d).coord U (log k)‖)) →
    WitnessMovingOrdinaryTupleSummable D β ξ hT S.family S.member cut y r out →
    ∀ (τ : Fin 2 → AddChar HexCoord ℂ), (∀ w x, ‖τ w x‖ = 1) →
      ∀ (κ ρ scale : ℝ), 0 < ρ → 0 < scale →
        2 * ρ * Real.sqrt scale ≤ r → κ * Real.sqrt scale ≤ s / 2 →
    let Λ := torusFirstStepModePeriodLattice T
    let b₀ j := (out j).2
    let x j := -torusFirstStepModeQuotientEquiv T (out j).1
    let v : ℂ := Fintype.card (HexCoord ⧸ Λ)
    let nsite : ℂ := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let fourier := lastModeFourierNormalization T
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let weight j := if b₀ j then v * (fourier * (nsite⁻¹ * (rB : ℂ)⁻¹))
      else v⁻¹ * (fourier⁻¹ * (v * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)))
    let rows f := lastModeUltravioletRelativeRows Λ τ
      (lastModeUltravioletMeanRows Λ (lastMode_ultravioletGroupedSiteRows b₀ x
        (fun U => f U * ∏ i, weight (U.orderEmbOfFin rfl i))))
    let actual U := (monomialBasis d).coord U (∑' k, log k)
    finiteVolumeJetRowNorm Λ (fun n α z =>
      finiteVolumeBBFAlternatingRow Λ τ (rows actual n) α z -
      finiteVolumeBBFAlternatingRow Λ τ (rows regular n) α z) κ ρ scale ≤
      ENNReal.ofReal ((scale ^ 2)⁻¹ * (B * Real.exp (-b * Real.rpow β (2 / 5)) *
        Real.exp (-(2 * η * a * (T.scale : ℝ))))) := by
  exact lastMode_movingUltraviolet_physicalExceptionalChartError_uniform_of_cutoffInterval D hexistence hparity K id
    family cutOf d d r hd hr
    (fun w => ⟨(hcut w).1, (hcut w).2.1, (hcut w).2.2.ge, (hcut w).2.2.le⟩)
    p M b hp hM hb hpress hexterior hmargin
    Cfast rowRadius rowMass hCfast hrowRadius hrowMass hfast hrow

end TiltedIsing.Impl.Transfer
