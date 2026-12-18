-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3FirstStepMember
public import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightMatchedGeometry
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleynUniformWitness
import Mathlib.Tactic

/-! # Uniform motion of the zero-source matching data -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Weak51

/-- The full-scale C3 chart uses the dressed point and differential of the supplied
packet member. The compact liquid weight set gives a single linear bound
in the chart parameter (Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem physicalPacketFive_c3Geometry_on_member (W : CoefficientRgCompactLiquidWeightSet) :
    ∃ S G : ℝ, 0 < S ∧ 0 < G ∧
      ∀ {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
        (P : C3FirstStepMember W support s b), s.val ≤ S → b ≤ 1 →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let D := P.O i y
        let ell₀ := bareGradientCoordinates (kasteleynBareDispersion i.val)
          (physicalPlaneToComplex (liquidRootPlus i.val))
        ‖D.shell.p 0 - liquidRootPlus i.val‖ +
          ‖(coefficientRgShellMatchedDispersion D).ell - ![ell₀.1, ell₀.2]‖ ≤
          G * physicalChartParameterNorm y.val := by
  obtain ⟨d, hd, hdet⟩ := kasteleynFamily_base_det_uniform W
  let N := 4 * 1 / d
  let C := dressedChartEstimateConstant N 2
  let η := dressedChartEstimateScale N 2
  have hN : 0 < N := by dsimp [N]; positivity
  have hC : 0 < C := dressedChartEstimateConstant_pos hN (by norm_num)
  have hη : 0 < η := dressedChartEstimateScale_pos hN (by norm_num)
  refine ⟨min 1 (η / 2), 2 * C, lt_min one_pos (by positivity), by positivity, ?_⟩
  intro support s b P hs hb i y D ell₀
  let w := i.val
  let B := (P.source i).chart
  have hB : B = (kasteleynDressedDispersionSourceDataC3 w).chart :=
    congrArg DressedDispersionSourceData.chart (P.source_eq i)
  have hEstimate : DressedChartEstimateAt B C η := by
    refine dressedDispersionFamily_chartEstimateAt_of_bounds B (N := N) (L := 2)
      ?_ (by norm_num) ?_
    · rw [hB]
      exact physicalParameterInverseNorm_le_of_det
        ((kasteleynDressedDispersionSourceDataC3 w).chart.simpleZero 0)
        (kasteleynBareGradientCoordinates_norm_le w _) hd (hdet w i.property)
    · intro z
      rw [hB]
      change ‖fderiv ℝ (kasteleynBareDispersion w).μ z -
        fderiv ℝ (kasteleynBareDispersion w).μ (kasteleynFamilyPoint w 0)‖ ≤ _
      rw [kasteleynBareDispersion_fderiv, kasteleynBareDispersion_fderiv]
      exact kasteleynBareDifferential_sub_norm_le w _ _
  have hs₁ : s.val ≤ 1 := hs.trans (min_le_left ..)
  have hsη : b * s.val ^ 2 < η := calc
    _ ≤ s.val ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hb
    _ ≤ s.val := by nlinarith only [mul_nonneg s.property.le (sub_nonneg.mpr hs₁)]
    _ ≤ η / 2 := hs.trans (min_le_right ..)
    _ < η := by linarith
  obtain ⟨_, hpoint, hell⟩ := hEstimate s.val s.property b hs₁ P.hb hsη y.val y.property
  let setup := sourceFastSetup (P.fast i) y
  have hcenter : D.shell.p 0 = Complex.equivRealProd
      (dressedDispersionFamilyChartPoint B s y.val) := by
    change (P.O i y).shell.p 0 = _
    rw [(P.chart i y).2.1]
    rfl
  have hbare : Complex.equivRealProd (B.p 0) = liquidRootPlus w := by
    rw [hB]
    ext <;> simp [kasteleynDressedDispersionSourceDataC3, kasteleynDressedDispersionSourceData,
      kasteleynFamilyChart,
      kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hpoint' : ‖D.shell.p 0 - liquidRootPlus w‖ ≤ C * s.val * physicalChartParameterNorm y.val := by
    rw [hcenter, ← hbare]
    change ‖Complex.equivRealProdCLM (dressedDispersionFamilyChartPoint B s y.val) -
      Complex.equivRealProdCLM (B.p 0)‖ ≤ _
    rw [← map_sub]
    exact (max_le (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)).trans hpoint
  have hBareCoeff : bareGradientCoordinates B.D (B.p 0) = ell₀ := by
    rw [hB]
    rfl
  rw [hBareCoeff] at hell
  change ‖physicalDispersionLinearCoefficient setup - ell₀‖ ≤ _ at hell
  have hEll : (coefficientRgShellMatchedDispersion D).ell =
      ![(physicalDispersionLinearCoefficient setup).1, (physicalDispersionLinearCoefficient setup).2] := by
    funext k
    change linearDispersion (P.O i y).shell 0 (jetMomentumBasis k) = _
    rw [(P.chart i y).2.2.2.1]
    fin_cases k <;> simp [setup, C3FirstStepMember.fast, jetMomentumBasis, physicalDispersionLinearPlus,
      Matrix.cons_val_fin_one]
  have hy₀ : 0 ≤ physicalChartParameterNorm y.val := by
    unfold physicalChartParameterNorm
    positivity
  have hell' : ‖(coefficientRgShellMatchedDispersion D).ell - ![ell₀.1, ell₀.2]‖ ≤
      C * physicalChartParameterNorm y.val := by
    rw [hEll]
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC.le hy₀)).2
    intro k
    fin_cases k
    · exact (norm_fst_le (physicalDispersionLinearCoefficient setup - ell₀)).trans hell
    · exact (norm_snd_le (physicalDispersionLinearCoefficient setup - ell₀)).trans hell
  calc
    _ ≤ C * s.val * physicalChartParameterNorm y.val +
        C * physicalChartParameterNorm y.val := add_le_add hpoint' hell'
    _ ≤ 2 * C * physicalChartParameterNorm y.val := by
      have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hs₁) hy₀
      nlinarith only [h]

end TiltedIsing.Impl.RG.Packet3
