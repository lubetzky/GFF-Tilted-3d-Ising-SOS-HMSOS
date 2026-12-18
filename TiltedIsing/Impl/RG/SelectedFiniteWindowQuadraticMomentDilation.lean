-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticDilation
import all TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import all TiltedIsing.Impl.RG.ReferenceUVTorusDilationMeasure
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Tactic

/-! # Pulling a quadratic quotient moment through real dilation -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem torusNorm_le_dilated (L s : ℝ) (hL : 0 < L) (hs : 0 < s) (x : ℝ × ℝ) :
    ‖referenceUV_toSquareTorus L x‖ ≤ s⁻¹ * ‖referenceUV_toSquareTorus (s*L) (s • x)‖ := by
  let T := s*L
  let : Fact (0 < T) := ⟨mul_pos hs hL⟩
  let z := referenceUV_toSquareTorus T (s • x)
  let y := referenceUV_squareCellLift T z
  let a := referenceUV_liftImageIndex T (s • x) y
  have hy : y = s • x + referenceUV_imageDisplacement T a :=
    referenceUV_add_image_of_quotient_eq T (s • x) y (referenceUV_squareCellLift_quotient T z)
  have hx : s⁻¹ • y = x + referenceUV_imageDisplacement L a := by
    rw [hy, smul_add, ← mul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    congr 1
    apply Prod.ext <;> simp only [T, referenceUV_imageDisplacement, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] <;> field_simp [hs.ne']
  have hq := referenceUV_toSquareTorus_add_image L x a
  rw [← hx] at hq
  calc
    ‖referenceUV_toSquareTorus L x‖ = ‖referenceUV_toSquareTorus L (s⁻¹ • y)‖ :=
      congrArg norm hq.symm
    _ ≤ ‖s⁻¹ • y‖ := referenceUV_toSquareTorus_norm_le L _
    _ = s⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), referenceUV_squareCellLift_norm T
        (mul_pos hs hL)]

/-- The real C.3 dilation pulls the squared quotient displacement back
with at most a fixed width factor. The coefficient multiplier is kept
outside the signed measure before taking variation. -/
theorem quadraticWindowMoment_le_of_dilation
    (L s c : ℝ) (hL : 0 < L) (hs : 0 < s)
    (μ ν : VM 2 0) (h : μ.map (fun x => s • x) = c • ν) :
    let d (x : Pos 2 0) := x (.inl 1) - x (.inl 0)
    (∫⁻ x, 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus L (d x)‖^2) ∂μ.variation) ≤
      ENNReal.ofReal (max 1 ((s⁻¹)^2)) * ‖c‖ₑ *
        (∫⁻ x, 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus (s*L) (d x)‖^2) ∂ν.variation) := by
  intro d
  let S (x : Pos 2 0) : Pos 2 0 := s • x
  let U (x : Pos 2 0) : Pos 2 0 := s⁻¹ • x
  let W (T : ℝ) (x : Pos 2 0) := 1 + ENNReal.ofReal (2 * ‖referenceUV_toSquareTorus T (d x)‖^2)
  let A := ENNReal.ofReal (max 1 ((s⁻¹)^2))
  have hS : Measurable S := measurable_const_smul _
  have hU : Measurable U := measurable_const_smul _
  have hSU : U ∘ S = id := by
    funext x
    change s⁻¹ • s • x = x
    rw [← mul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hμ : μ = (μ.map S).map U := by rw [vmap_map μ hS hU, hSU, VectorMeasure.map_id]
  have hd : Measurable d := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hW (T : ℝ) (hT : 0 < T) : Measurable (W T) := by
    let : Fact (0 < T) := ⟨hT⟩
    exact measurable_const.add (ENNReal.measurable_ofReal.comp
      (measurable_const.mul (((referenceUV_toSquareTorus_measurable T).comp hd).norm.pow_const _)))
  have hpoint (x : Pos 2 0) : W L (U x) ≤ A * W (s*L) x := by
    have hdU : s • d (U x) = d x := by
      change s • ((s⁻¹ • x (.inl 1)) - (s⁻¹ • x (.inl 0))) = _
      rw [← smul_sub, ← mul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have hnorm := torusNorm_le_dilated L s hL hs (d (U x))
    rw [hdU] at hnorm
    have hm : (0 : ℝ) ≤ max 1 ((s⁻¹)^2) := (show (0 : ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
    have hp := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    rw [mul_pow] at hp
    have hProd := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) ((s⁻¹)^2))
      (sq_nonneg ‖referenceUV_toSquareTorus (s*L) (d x)‖)
    unfold W A
    simp only [← ENNReal.ofReal_one]
    rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity),
      ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1) (by positivity), ← ENNReal.ofReal_mul hm]
    apply ENNReal.ofReal_le_ofReal
    nlinarith only [hp, hProd, le_max_left (1 : ℝ) ((s⁻¹)^2)]
  calc
    (∫⁻ x, W L x ∂μ.variation) ≤ ∫⁻ x, W L x ∂(μ.map S).variation.map U := by
      apply lintegral_mono' _ le_rfl
      conv_lhs => rw [hμ]
      exact VectorMeasure.variation_map_le
    _ = ∫⁻ x, W L (U x) ∂(μ.map S).variation := lintegral_map (hW L hL) hU
    _ ≤ ∫⁻ x, A * W (s*L) x ∂(μ.map S).variation := lintegral_mono hpoint
    _ = _ := by
      rw [lintegral_const_mul _ (hW _ (mul_pos hs hL)), show μ.map S = c • ν from h,
        VectorMeasure.variation_smul, lintegral_smul_measure, mul_assoc]
      rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
