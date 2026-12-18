-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3MatchedAssembly
public import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness

/-! # Uniform bare witnesses for the full-scale C3 fast covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers

/-- The bare Kasteleyn bounds give common witness constants on the C3
source data. The resulting witness controls the C3 adapted cutoff. -/
theorem kasteleynDressedSourceWitnessC3_uniform (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ d δ A ρ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < A ∧ 0 < ρ ∧ ∀ w ∈ W.weights,
      ∃ Wt : DressedSourceWitness (kasteleynDressedDispersionSourceDataC3 w),
        Wt.chart.scaleBound = dressedSourceWitnessScale 1 d 2 δ ∧
        Wt.chart.matrixBound = dressedSourceWitnessMatrixBound 1 d 2 ∧
        Wt.branchRadius = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.point.pointBound = dressedChartEstimateConstant (4 * 1 / d) 2 ∧
        Wt.point.scaleBound = dressedChartEstimateScale (4 * 1 / d) 2 ∧
        Wt.separation = δ ∧ Wt.gevreyAmplitude = A ∧ Wt.gevreyRadius = ρ ∧
        Wt.chart.fixedChartRadius = δ / 4 := by
  obtain ⟨d, hd, hdW⟩ := kasteleynFamily_base_det_uniform W
  obtain ⟨δ, hδ, hδW⟩ := kasteleynFamilyPoint_separation_uniform W
  obtain ⟨A, ρ, hA, hρ, hGev⟩ := kasteleynSymbol_gevrey_uniform
  refine ⟨d, δ, A, ρ, hd, hδ, hA, hρ, fun w hw => ?_⟩
  have hfun : (fun k : ℝ × ℝ =>
      (kasteleynDressedDispersionSourceDataC3 w).chart.D.μ (physicalPlaneToComplex k)) =
      kasteleynSymbol w := by
    funext k
    exact kasteleynBareDispersion_plane w k
  apply dressedSourceWitness_of_bounds_with_fixedChartRadius (kasteleynDressedDispersionSourceDataC3 w)
    (kasteleynBareGradientCoordinates_norm_le w _) hd (hdW w hw) (by norm_num)
  · intro z
    change ‖fderiv ℝ (kasteleynBareDispersion w).μ z -
      fderiv ℝ (kasteleynBareDispersion w).μ (kasteleynFamilyPoint w 0)‖ ≤ _
    rw [kasteleynBareDispersion_fderiv, kasteleynBareDispersion_fderiv]
    exact kasteleynBareDifferential_sub_norm_le w _ _
  · exact hδ
  · exact hδW w hw
  · exact hA
  · exact hρ
  · intro n q
    rw [hfun]
    exact hGev w n q

/-- The C3 dressing data with a specified admissible witness. -/
@[expose] noncomputable def kasteleynDressedDispersionSourceWithC3 (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceDataC3 w)) :
    DressedSourceWitnessedData :=
  ⟨kasteleynDressedDispersionSourceDataC3 w, W⟩

/-- The moving fast family built with the C3 source and its uniform bare witness. -/
noncomputable abbrev kasteleynMovingFastFamilyC3 (w : LiquidHoneycombWeights)
    (W : DressedSourceWitness (kasteleynDressedDispersionSourceDataC3 w))
    (s : {x : ℝ // 0 < x}) (b : ℝ) (hb : 0 < b)
    (hs : s.val ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWithC3 w W))
    (hbs : b ≤ dressedSourceFastScale (kasteleynDressedDispersionSourceWithC3 w W)) :
    DressedDispersionSourceFastFamily :=
  ⟨kasteleynDressedDispersionSourceWithC3 w W, s, b, hb, hs, hbs⟩

end TiltedIsing.Impl.RG.Packet3
