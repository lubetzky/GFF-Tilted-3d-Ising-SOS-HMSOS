-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformMovingFastRows
public import TiltedIsing.Impl.RG.CoefficientRgMovingOuterCutoff
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynData

import Mathlib.Tactic

/-! # Compact-uniform physical fast rows and Gram reserve -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The physical Kasteleyn moving families at fixed common scales admit shared Gram and weighted
row reserves (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). Both bounds use the same witnesses,
cutoffs and fast covariance. The same witness meets the exact-zero and outer-chart bounds. -/
theorem coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (B a G : ℝ) (row : ℤ × ℤ → ℝ), 0 < B ∧ 0 < a ∧ 0 < G ∧
        (∀ x, 0 ≤ row x) ∧ Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x) ∧
        (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ G ∧
        ∀ w ∈ W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
            let F := kasteleynMovingFastFamilyOf w Wt s b hb hs hbs
            s.val ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            b ≤ dressedDispersionFamilyExactZeroScale F.source ∧
            s.val ≤ coefficientRgMovingOuterScaleLimit F.source ∧
            firstStepFamilyMovingSupportConstant F.source = A ∧
            (∀ y k, k ∈ physicalMomentumFundamentalSquare →
              ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ B) ∧
            ∀ y : DressedSourceParameter s.val b,
              (∀ x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ row x) ∧
              (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
                ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement F y
                  (fatPatternSymbolNeighbor x r)‖ ≤ row x) := by
  classical
  rcases W.weights.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · exact ⟨1, 1, one_pos, one_pos, fun _ _ _ _ _ =>
      ⟨1, 1, 1, (fun _ => 0), one_pos, one_pos, one_pos, by simp, by simp, by simp, by simp [hempty]⟩⟩
  obtain ⟨_, δ, _, _, _, hδ, _, _, hW⟩ :=
    kasteleynDressedSourceWitness_uniform_with_fixedChartRadius W
  choose Wt hscale hmat hbranch hpoint hpointScale hsep hamp hgev hchart using
    fun (w : W.weights) => hW w w.property
  let i₀ : W.weights := ⟨w₀, hw₀⟩
  let S (w : W.weights) := kasteleynDressedDispersionSourceWith w (Wt w)
  let source := S i₀
  let ε := min (dressedSourceFastScale source)
    (min (dressedDispersionFamilyExactZeroScale source) (coefficientRgMovingOuterScaleLimit source))
  have hε : 0 < ε := lt_min (dressedSourceFastScale_spec source).1
    (lt_min (dressedDispersionFamilyExactZeroScale_pos source)
      (coefficientRgMovingOuterScaleLimit_pos source))
  have hscales (i : W.weights) :
      dressedSourceFastScale (S i) = dressedSourceFastScale source ∧
      dressedDispersionFamilyNodeScale (S i) = dressedDispersionFamilyNodeScale source ∧
      dressedDispersionFamilyExactZeroScale (S i) = dressedDispersionFamilyExactZeroScale source :=
    dressedSourceScales_congr (B₁ := S i) (B₂ := source)
      ((hscale i).trans (hscale i₀).symm) ((hmat i).trans (hmat i₀).symm)
      ((hbranch i).trans (hbranch i₀).symm) ((hpoint i).trans (hpoint i₀).symm)
      ((hpointScale i).trans (hpointScale i₀).symm) ((hsep i).trans (hsep i₀).symm)
      ((hamp i).trans (hamp i₀).symm) ((hgev i).trans (hgev i₀).symm)
  have houter (i : W.weights) :
      coefficientRgMovingOuterScaleLimit (S i) = coefficientRgMovingOuterScaleLimit source := by
    simp only [coefficientRgMovingOuterScaleLimit, dressedSourceBareZeroSeparation,
      dressedSourceChartControl, source, S]
    change min 1 ((Wt i).separation / 8) / (16 * (1 + 8 * (Wt i).chart.matrixBound)) =
      min 1 ((Wt i₀).separation / 8) / (16 * (1 + 8 * (Wt i₀).chart.matrixBound))
    rw [hsep i, hsep i₀, hmat i, hmat i₀]
  let support := firstStepFamilyMovingSupportConstant source
  refine ⟨ε, support, hε, firstStepFamilyMovingSupportConstant_pos _, fun s hs b hb hbε => ?_⟩
  have hs' (i : W.weights) : s.val ≤ dressedSourceFastScale (S i) := by
    rw [(hscales i).1]
    exact hs.trans (min_le_left _ _)
  have hb' (i : W.weights) : b ≤ dressedSourceFastScale (S i) := by
    rw [(hscales i).1]
    exact hbε.trans (min_le_left _ _)
  let Fast (i : W.weights) := kasteleynMovingFastFamilyOf i (Wt i) s b hb (hs' i) (hb' i)
  let r := min (s.val / (16 * (Wt i₀).chart.matrixBound)) (δ / 8)
  have hr : 0 < r := lt_min
    (div_pos s.property (mul_pos (by norm_num) (Wt i₀).chart.matrixBound_pos))
    (by positivity)
  have h : CoefficientRgFastPlateauUniformInputs W Subtype.val Fast r := by
    refine ⟨hr, Subtype.property, ?_, ?_, ?_, ?_⟩
    · intro i y k
      exact congrFun (kasteleynMovingFastFamilyOf_mu i (Wt i) s b hb (hs' i) (hb' i) y) k
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 0) = liquidRootPlus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change Complex.equivRealProd (kasteleynFamilyPoint i 1) = liquidRootMinus i
      ext <;> simp [kasteleynFamilyPoint, physicalPlaneToComplex]
    · intro i
      change r ≤ min (s.val / (16 * (Wt i).chart.matrixBound)) ((Wt i).chart.fixedChartRadius / 2)
      rw [hmat i, ← hmat i₀, hchart i]
      refine le_min (min_le_left _ _) ?_
      exact (min_le_right _ _).trans_eq (by ring)
  let T := 2 * (Wt i₀).chart.matrixBound / s.val
  have hT : 0 ≤ T := div_nonneg
    (mul_nonneg (by norm_num) (Wt i₀).chart.matrixBound_pos.le) s.property.le
  have hcut := coefficientRgMovingCutoff_uniformGevreyTwo_of_chartBounds Fast hT
    (fun _ => rfl) (fun i => by
      change 2 * (Wt i).chart.matrixBound / s.val ≤ T
      dsimp [T]
      rw [hmat i, hmat i₀])
  obtain ⟨B, hB, hbound⟩ := coefficientRgMovingFastCovariance_uniformBound_of_plateauInputs h
  obtain ⟨a, G, row, ha, hG, hnn, hsum, hmass, hrow⟩ :=
    coefficientRgMovingFastRows_of_plateau_and_cutoff h hcut
  refine ⟨B, a, G, row, hB, ha, hG, hnn, hsum, hmass, fun w hw => ?_⟩
  let i : W.weights := ⟨w, hw⟩
  have hεzero : ε ≤ dressedDispersionFamilyExactZeroScale source :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hsZero : s.val ≤ dressedDispersionFamilyExactZeroScale (S i) :=
    (hscales i).2.2.symm ▸ hs.trans hεzero
  have hbZero : b ≤ dressedDispersionFamilyExactZeroScale (S i) :=
    (hscales i).2.2.symm ▸ hbε.trans hεzero
  have hsOuter : s.val ≤ coefficientRgMovingOuterScaleLimit (S i) :=
    (houter i).symm ▸ hs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨Wt i, hs' i, hb' i, hsZero, hbZero, hsOuter, ?_, ?_, hrow i⟩
  · change (Wt i).chart.matrixBound + (Wt i).point.pointBound =
      (Wt i₀).chart.matrixBound + (Wt i₀).point.pointBound
    rw [hmat i, hmat i₀, hpoint i, hpoint i₀]
  · intro y k hk
    exact hbound i y k (by simpa [physicalMomentumFundamentalSquare, momentumSquare] using hk)

/-- The physical Kasteleyn moving families at fixed common scales admit shared Gram and weighted
row reserves (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]; §5.5.2 [`sec:finite-volume-sources`]). Both bounds use the same witnesses,
cutoffs and fast covariance. -/
theorem coefficientRgKasteleynMovingFastRows_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧ ∀ (s : {x : ℝ // 0 < x}), s.val ≤ ε → ∀ b : ℝ, ∀ hb : 0 < b, b ≤ ε →
      ∃ (B a G : ℝ) (row : ℤ × ℤ → ℝ), 0 < B ∧ 0 < a ∧ 0 < G ∧
        (∀ x, 0 ≤ row x) ∧ Summable (fun x => firstIntegrationTreeSpatialWeight a x * row x) ∧
        (∑' x, firstIntegrationTreeSpatialWeight a x * row x) ≤ G ∧
        ∀ w ∈ W.weights,
          ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceData w),
          ∃ hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
          ∃ hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWith w Wt),
            let F := kasteleynMovingFastFamilyOf w Wt s b hb hs hbs
            firstStepFamilyMovingSupportConstant F.source = A ∧
            (∀ y k, k ∈ physicalMomentumFundamentalSquare →
              ‖movingFastCovarianceSymbol (sourceFastSetup F y) k‖ ≤ B) ∧
            ∀ y : DressedSourceParameter s.val b,
              (∀ x, ‖dressedSourceFastSpatialMatrixElement F y x‖ ≤ row x) ∧
              (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
                ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement F y
                  (fatPatternSymbolNeighbor x r)‖ ≤ row x) := by
  obtain ⟨ε, A, hε, hA, hrows⟩ := coefficientRgKasteleynMovingFastRows_uniform_with_outerCutoff W
  refine ⟨ε, A, hε, hA, fun s hs b hb hbε => ?_⟩
  obtain ⟨B, a, G, row, hB, ha, hG, hn, hsum, hmass, h⟩ := hrows s hs b hb hbε
  refine ⟨B, a, G, row, hB, ha, hG, hn, hsum, hmass, fun w hw => ?_⟩
  obtain ⟨Wt, hs', hb', _, _, _, hsupport, hbound, hrow⟩ := h w hw
  exact ⟨Wt, hs', hb', hsupport, hbound, hrow⟩

end TiltedIsing.Impl.RG
