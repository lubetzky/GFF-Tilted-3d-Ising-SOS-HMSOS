-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuadraticMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryLiftWeightedLimit
import TiltedIsing.Impl.Reference.C3QuarticOccupiedMomentTransfer

/-! # Spatial variation of the incoming kinetic subtraction -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem kineticPair_spatialWeight_sq_le (κ : ℝ) (hκ : 0 < κ)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    let y := x (.inl 0) - x (.inl 1)
    let C : ℝ := 2 * (1 + ((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ))
    (referenceUV_steinerEdgeWeight (κ/4) y 0)^2 ≤
      C * referenceUV_steinerEdgeWeight κ ((2 : ℝ) • y) 0 := by
  intro y C
  let d := ‖y‖
  have hd : 0 ≤ d := norm_nonneg _
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hMoment : (1+d)^2 ≤ C * Real.exp ((κ/2) * Real.sqrt d) := by
    have hPow := displacement_pow_le_exp hκ hd 2
    have hExp : 1 ≤ Real.exp ((κ/2) * Real.sqrt d) := Real.one_le_exp (by positivity)
    calc
      _ ≤ 2*(1+d^2) := by nlinarith [sq_nonneg (d-1)]
      _ ≤ 2*(Real.exp ((κ/2) * Real.sqrt d) +
          (((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ)) *
            Real.exp ((κ/2) * Real.sqrt d)) :=
        mul_le_mul_of_nonneg_left (add_le_add hExp hPow) (by norm_num)
      _ = _ := by dsimp only [C]; ring
  simp only [referenceUV_steinerEdgeWeight, dist_zero_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  change ((1+d)^2 * Real.exp (2*(κ/4)*Real.sqrt d))^2 ≤
    C * ((1+2*d)^2 * Real.exp (2*κ*Real.sqrt (2*d)))
  have hExp : (κ/2)*Real.sqrt d + (2*(κ/4)*Real.sqrt d + 2*(κ/4)*Real.sqrt d) ≤
      2*κ*Real.sqrt (2*d) := by
    have hS := Real.sqrt_le_sqrt (show d ≤ 2*d by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hS hκ.le, Real.sqrt_nonneg d, Real.sqrt_nonneg (2*d),
      mul_nonneg hκ.le (Real.sqrt_nonneg d)]
  calc
    _ = (1+d)^2 * ((1+d)^2 *
        Real.exp (2*(κ/4)*Real.sqrt d + 2*(κ/4)*Real.sqrt d)) := by
      rw [Real.exp_add]
      ring
    _ ≤ (1+2*d)^2 * ((C * Real.exp ((κ/2)*Real.sqrt d)) *
        Real.exp (2*(κ/4)*Real.sqrt d + 2*(κ/4)*Real.sqrt d)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
        (mul_le_mul_of_nonneg_right hMoment (Real.exp_pos _).le) (by positivity) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc C, ← Real.exp_add]
      calc
        _ ≤ (1+2*d)^2 * (C * Real.exp (2*κ*Real.sqrt (2*d))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hExp) hC) (sq_nonneg _)
        _ = _ := by ring

/-- The signed centered seed subtraction converges at a positive planar
spatial exponent, with a stronger spatial price on its plane limit.
The exponent is chosen before the ratio and chirality. -/
theorem nativeCenteredC3KineticCoefficient_seedSpatialLimit
    (Q : GMT20Parameters) (s : ℝ) (hs : 0 < s) :
    ∃ κ > 0, ∀ (z : ℂ) (v : ℤˣ),
      let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
      let F q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q
      let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation F)).map nativeCenteredKineticPositions
      let U T := nativeCenteredC3KineticCoefficient Q s T 0 z a v
      IsFiniteMeasure ν.variation ∧
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation) < ⊤ ∧
      Tendsto (fun T : ℝ => ∫⁻ x, referencePlanar_steinerWeight (κ/4) x
        ∂(U T - ν).variation) atTop (𝓝 0) := by
  obtain ⟨C,κ,_,hκ,H⟩ := nativeCenteredC3KineticCoefficient_weightedMass Q
  refine ⟨κ,hκ,?_⟩
  intro z v a F ν U
  let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
  let W (x : X) := referenceUV_steinerEdgeWeight κ
    ((2 : ℝ) • (x (.inl 0) - x (.inl 1))) 0
  have hW : Continuous W := by unfold W referenceUV_steinerEdgeWeight; fun_prop
  have hW₀ (x : X) : 0 ≤ W x := by unfold W referenceUV_steinerEdgeWeight; positivity
  let M := ENNReal.ofReal (2*C*‖z‖)
  have hU : ∀ᶠ T : ℝ in atTop, (∫⁻ x, ENNReal.ofReal (W x) ∂(U T).variation) ≤ M := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    simpa only [pow_zero,div_one,W,U,M,a,mul_assoc,mul_left_comm,mul_comm]
      using H Q rfl s T hs hT 0 z v
  obtain ⟨hν,hDist⟩ := tendsto_nativeCenteredC3KineticCoefficient_variation Q s 0 z a v
  have hD : Tendsto (fun T => VectorMeasure.etvDist (U T) ν) atTop (𝓝 0) := hDist
  have hνW : (∫⁻ x, ENNReal.ofReal (W x) ∂ν.variation) ≤ M := by
    simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hW₀ _)] using
      (Weak51.FiniteWindow.displacementSq_lintegral_le_of_etvDist U ν (fun x => Real.sqrt (W x))
        (hW.sqrt.measurable) M hD (by
          simpa only [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hW₀ _)] using hU))
  refine ⟨hν,(lintegral_mono (kineticPair_spatialWeight_le κ hκ.le)).trans_lt
    (hνW.trans_lt ENNReal.ofReal_lt_top),?_⟩
  let R := 2*(1+((2*2 : ℕ).factorial : ℝ)/(κ/2)^(2*2 : ℕ))
  let w (x : X) := referenceUV_steinerEdgeWeight (κ/4) (x (.inl 0) - x (.inl 1)) 0
  have hw : Measurable w := by unfold w referenceUV_steinerEdgeWeight; fun_prop
  have hw₀ (x : X) : 0 ≤ w x := by unfold w referenceUV_steinerEdgeWeight; positivity
  have hMoment : ∀ᶠ T : ℝ in atTop,
      (∫⁻ x, ENNReal.ofReal (w x)^2 ∂(U T - ν).variation) ≤ ENNReal.ofReal R*(M+M) := by
    filter_upwards [hU] with T hTU
    have hb (x : X) : ENNReal.ofReal (w x)^2 ≤ ENNReal.ofReal R * ENNReal.ofReal (W x) := by
      rw [← ENNReal.ofReal_pow (hw₀ x), ← ENNReal.ofReal_mul (by unfold R; positivity)]
      exact ENNReal.ofReal_le_ofReal (kineticPair_spatialWeight_sq_le κ hκ x)
    refine (lintegral_mono' VectorMeasure.variation_sub_le hb).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_measure]
    exact mul_le_mul' le_rfl (add_le_add hTU hνW)
  have hLim := packet7C3_weightedVariation_tendsto_of_secondMoment
    (fun T => (U T - ν).variation) w hw hw₀ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩)) hDist hMoment
  simpa only [kineticPair_planarWeight, w] using hLim

end TiltedIsing.Impl.Reference.Packet7R1
