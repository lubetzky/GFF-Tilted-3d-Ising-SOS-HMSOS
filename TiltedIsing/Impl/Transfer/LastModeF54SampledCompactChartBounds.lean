-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantCompactGeometry
public import TiltedIsing.Impl.Transfer.LastModeF54SampledCompactQuadrature
import all TiltedIsing.Impl.Transfer.LastModeMovingUniformShellBounds
import Mathlib.Tactic

/-! # Common analytic bounds on the physical compact sampled charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers

set_option backward.isDefEq.respectTransparency false in
/-- An attained positive outer scale and compact Kasteleyn weights give
common forward and inverse chart bounds, curvature, and active dispersion
lower bounds for the adapted chart of each physical member
(the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_sampledCompactDispersionBounds_of_scaleFloor
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (F : K → DressedDispersionSourceExactZeroFamily) (s : ℝ) (hs : 0 < s)
    (hscale : ∀ w, s ≤ (F w).s₀.val)
    (hchart : ∀ w, (F w).source.chart = kasteleynFamilyChart w.val.toLiquidHoneycombWeights) :
    ∃ I U c A B : ℝ, 0 < I ∧ 0 < U ∧ 0 < c ∧ 0 < A ∧ 0 < B ∧
      ∀ (w : K) (a : DressedSourceParameter (F w).s₀.val (F w).bStar)
        (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv (F w).toSmall a →
      D.shell.D = physicalDressedDispersion ((F w).physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter ((F w).physicalSetup a) ∧
       D.shell.p 1 = physicalDispersionMinusCenter ((F w).physicalSetup a)) →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ U ∧
      ∀ (ν : Fin 2) (q : ℝ × ℝ),
        c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
        ‖D.shell.differential ν‖ ≤ B ∧
        ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
        ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
          A * momentumNorm q ^ 2 ∧
        ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
          c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖ := by
  obtain ⟨c₀, hc₀, hlower⟩ := rgDressedFourierDispersion_globalLower_of_kasteleynScaleFloor
    K hK id F s hs hscale hchart
  obtain ⟨A, hA, hjet⟩ := rgDressedFourierDispersion_jets_of_kasteleynScaleFloor
    id F s hs hscale hchart
  let M := (8 * s)⁻¹
  have hM : 0 < M := by dsimp only [M]; positivity
  let I := 8 * M
  let U := 2 * M
  let c := min c₀ (I⁻¹) / Real.sqrt 2
  let B := Real.sqrt 2 * U
  have hi : 0 < I := by dsimp only [I]; positivity
  have hu : 0 < U := by dsimp only [U]; positivity
  have hTwo : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hc : 0 < c := div_pos (lt_min hc₀ (inv_pos.mpr hi)) hTwo
  refine ⟨I, U, c, A, B, hi, hu, hc, hA, mul_pos hTwo hu, ?_⟩
  intro w a D hAeq hSymbol hCenter
  let m := (dressedSourceChartControl (F w).source).matrixBound
  have hm : 0 < m := (dressedSourceChartControl (F w).source).matrixBound_pos
  have hfast : (F w).s₀.val ≤ dressedSourceFastScale (F w).source := (F w).toFast.s₀_small
  have hcap : s ≤ 1 / (8 * m * ((dressedSourcePointEstimate (F w).source).pointBound + 1)) :=
    (hscale w).trans (hfast.trans
      (by simpa only [m, one_div] using (dressedSourceFastScale_spec (F w).source).2.2.2.1))
  have hmM : m ≤ M := by
    have hp := (dressedSourcePointEstimate (F w).source).pointBound_pos
    have h := (le_div_iff₀ (by positivity : 0 <
      8 * m * ((dressedSourcePointEstimate (F w).source).pointBound + 1))).mp hcap
    dsimp only [M]
    rw [inv_eq_one_div, le_div_iff₀ (by positivity)]
    nlinarith only [h, mul_nonneg (mul_nonneg hs.le hm.le) hp.le]
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := by
    rw [hAeq]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le (F w).toSmall a).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * m) ≤ I
    dsimp only [I]
    linarith only [hmM]
  have hLin : ‖D.A.toContinuousLinearMap‖ ≤ U := by
    rw [hAeq]
    exact ((F w).toSmall.adaptedCoordinateEquiv_norm_le a).trans
      (mul_le_mul_of_nonneg_left hmM (by norm_num))
  have hjet' (x : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D x‖ ≤ A := by
    rw [hSymbol]
    exact hjet w a x 2 (by norm_num)
  refine ⟨hInv, hLin, ?_⟩
  intro ν q
  refine ⟨?_, ?_, hjet' q, ?_, ?_⟩
  · rw [adaptedLinearDispersion_norm]
    have hqin : ‖q‖ ≤ I * momentumNorm (D.A q) := by
      calc
        ‖q‖ = ‖D.A.symm (D.A q)‖ := by rw [D.A.symm_apply_apply]
        _ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ :=
          D.A.symm.toContinuousLinearMap.le_opNorm _
        _ ≤ _ := mul_le_mul hInv (momentumProductNorm_le _) (norm_nonneg _) hi.le
    have hmc : c * momentumNorm q ≤ I⁻¹ * ‖q‖ := by
      calc
        _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
          mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
        _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
    exact hmc.trans (by simpa only [inv_mul_cancel_left₀ hi.ne'] using
      mul_le_mul_of_nonneg_left hqin (inv_nonneg.mpr hi.le))
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hTwo.le hu.le)
    intro v
    change ‖linearDispersion D.shell ν v‖ ≤ B * ‖v‖
    rw [adaptedLinearDispersion_norm]
    calc
      _ ≤ Real.sqrt 2 * ‖D.A v‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ Real.sqrt 2 * (U * ‖v‖) := mul_le_mul_of_nonneg_left
        ((D.A.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hLin (norm_nonneg _))) hTwo.le
      _ = _ := by dsimp only [B]; ring
  · have ht := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 A hA.le hjet' (D.shell.p ν) q
    rw [D.shell.zero, sub_zero, (D.shell.hasDifferential ν).fderiv] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (momentumProductNorm_le _) 2) hA.le)
  · intro j hχ
    let k := rgFourierProjection (D.shell.p ν + q)
    have hz := hlower w a k
    change c₀ * min (dist k (rgFourierProjection (physicalDispersionPlusCenter ((F w).physicalSetup a))))
      (dist k (rgFourierProjection (physicalDispersionMinusCenter ((F w).physicalSetup a)))) ≤ _ at hz
    rw [← hCenter.1, ← hCenter.2, lastMode_adaptedSupport_nearerCenter D j ν q hχ,
      rgDressedFourierDispersion_projection, ← hSymbol] at hz
    refine le_trans ?_ hz
    calc
      _ ≤ c * (Real.sqrt 2 * ‖q‖) :=
        mul_le_mul_of_nonneg_left (momentumNorm_le_sqrt_two_mul_productNorm _) hc.le
      _ = min c₀ (I⁻¹) * ‖q‖ := by dsimp only [c]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)

end TiltedIsing.Impl.Transfer
