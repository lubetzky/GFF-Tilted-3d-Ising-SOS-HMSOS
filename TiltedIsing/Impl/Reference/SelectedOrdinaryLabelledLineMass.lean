-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryUniformLineJets
public import TiltedIsing.Impl.Reference.ReceivingInteraction
import all TiltedIsing.Impl.Reference.SelectedCenteredRestoredHaar
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # Pretrim spanning-line mass in the C.3 occurrence coordinates -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters

/-- Up to two derivatives on each occurrence give up to four on a line.
The C.3 field conversion and the placement Haar Jacobian both enter
this estimate. The spatial weight stays at the incoming radius. -/
theorem selectedOrdinaryLabelledLine_centralMass_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let d := c/2
        let r := ((2 : ℝ)^j)⁻¹
        let z := nativeStepRatio D g j
        ‖z‖ ≤ 1/2 → ∀ {L : ℝ}, 0 < L →
        ∀ (w : ℤˣ) (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ → ∀ a b : ℕ, a+b ≤ 4 →
          (∫⁻ x in Metric.closedBall (0 : ℝ × ℝ) (d*L/2),
            ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
            ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) * ((d : ℂ)⁻¹)^(a+b) *
              absorbedTorusShellCoordinate Q c L j z w a b (d⁻¹ • x)‖ₑ) ≤
              ENNReal.ofReal (B * r^(a+b) / r) := by
  obtain ⟨B, κ₀, hB, hκ₀, H⟩ := selectedOrdinary_coordinateWeightedMass_upTo P 4
  let C := s.val / (4 * (1+b*s.val))
  let K := max 1 C⁻¹
  have hC : 0 < C := by dsimp only [C]; positivity [s.property, P.hb]
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨(s.val/2) * K^4 * B, κ₀, by positivity [s.property], hκ₀, ?_⟩
  intro i g j D Q c d r z hz L hL w κ hκ hκcap a b hab
  let : Fact (0 < L) := ⟨hL⟩
  have hr : 0 < r := by dsimp only [r]; positivity
  have hwidth : C ≤ d ∧ d ≤ 1/2 :=
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hd := hC.trans_le hwidth.1
  have hdK : d⁻¹ ≤ K := (inv_le_inv₀ hd hC).mpr hwidth.1 |>.trans (le_max_right _ _)
  have hDstar : D.shell.dStar.val = s.val/2 :=
    congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  have hdEq : d * Q.sqrtDisc = s.val/2 := by
    dsimp only [d, c, packet7InitialRadius]
    rw [hDstar, ← packet7C3_discriminant_eq]
    change (2*(s.val/2)/Q.sqrtDisc/2) * Q.sqrtDisc = s.val/2
    field_simp [Q.sqrtDisc_pos.ne']
  let σ := r*d
  have hσ : 0 ≤ σ := by dsimp only [σ]; positivity
  have hσr : σ ≤ r := mul_le_of_le_one_right hr.le (hwidth.2.trans (by norm_num))
  let F (x : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (σ • x) 0) *
    ‖absorbedTorusShellCoordinate Q c L j z w a b x‖ₑ
  have hW : Measurable (fun x : ℝ × ℝ =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (σ • x) 0)) :=
    (show Continuous (fun x : ℝ × ℝ => referenceUV_steinerEdgeWeight κ (σ • x) 0) by
      simp only [referenceUV_steinerEdgeWeight, dist_zero_right]
      fun_prop).measurable.ennreal_ofReal
  have hF : Measurable F :=
    hW.mul (continuous_torusProbeKernel c L (fun p =>
      infraredMomentumPower a b p * Q.shellMultiplier c j z w p)).enorm.measurable
  have hplane := (H i j z hz w κ σ hκ hκcap hσ hσr a b hab).2 L
  change (∫⁻ y, F (referenceUV_squareCellLift L y)) ≤ ENNReal.ofReal (B*r^(a+b)/r) at hplane
  rw [(referenceUV_squareCellLift_preserving L).lintegral_comp hF] at hplane
  have hline (x : ℝ × ℝ) :
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) 0) *
        ‖(-(Q.sqrtDisc : ℂ)/(d : ℂ)) * ((d : ℂ)⁻¹)^(a+b) *
          absorbedTorusShellCoordinate Q c L j z w a b (d⁻¹ • x)‖ₑ =
      ENNReal.ofReal ((Q.sqrtDisc/d)*(d⁻¹)^(a+b)) * F (d⁻¹ • x) := by
    have hσx : σ • (d⁻¹ • x) = r • x := by
      rw [smul_smul, show σ*d⁻¹ = r by dsimp only [σ]; field_simp [hd.ne']]
    unfold F
    rw [hσx, enorm_mul, ← ofReal_norm, norm_mul, norm_div, norm_neg, norm_pow, norm_inv,
      Complex.norm_of_nonneg Q.sqrtDisc_pos.le, Complex.norm_of_nonneg hd.le]
    ac_rfl
  simp_rw [hline]
  have hFm : Measurable (fun x : ℝ × ℝ => F (d⁻¹ • x)) :=
    hF.comp (measurable_const_smul _)
  rw [lintegral_const_mul _ hFm, lintegral_restrict_square_rescale L hd F hF]
  refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hplane)).trans ?_
  have hQ : 0 ≤ (Q.sqrtDisc/d)*(d⁻¹)^(a+b) := by positivity [Q.sqrtDisc_pos]
  rw [← ENNReal.ofReal_mul (sq_nonneg d), ← ENNReal.ofReal_mul hQ]
  apply ENNReal.ofReal_le_ofReal
  have hcoef : (d⁻¹)^(a+b) ≤ K^4 :=
    (pow_le_pow_left₀ (by positivity) hdK _).trans (pow_le_pow_right₀ hK hab)
  calc
    _ = (d*Q.sqrtDisc) * (d⁻¹)^(a+b) * (B * r^(a+b) / r) := by
      rw [← mul_assoc]
      congr 1
      field_simp [hd.ne']
    _ ≤ _ := by
      rw [hdEq]
      simpa only [mul_div_assoc, mul_assoc] using
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ B * r^(a+b) / r by positivity)) (show 0 ≤ s.val/2 by positivity [s.property])

end TiltedIsing.Impl.Reference.Packet7R1
