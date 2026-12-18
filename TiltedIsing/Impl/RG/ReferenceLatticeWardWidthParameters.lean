-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianWidth
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # The Ward parameter record for a transported Gaussian -/

public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.RG

/-- The normalized potential obtained by dilating the physical unit Gaussian by `ρ`. -/
@[expose] noncomputable def referenceLatticeWardDilatedGaussian (ρ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ρ⁻¹ ^ 2 * gmt20GaussianPotential (ρ⁻¹ • x)

private theorem referenceLatticeWard_finrank_plane : Module.finrank ℝ (ℝ × ℝ) = 2 := by
  rw [Module.finrank_prod, Module.finrank_self]

theorem referenceLatticeWardDilatedGaussian_integral (ρ : ℝ) (hρ : 0 < ρ) :
    (∫ x, referenceLatticeWardDilatedGaussian ρ x) = 1 := by
  unfold referenceLatticeWardDilatedGaussian
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := volume) _ _
    (hR := (inv_pos.mpr hρ).le), referenceLatticeWard_finrank_plane,
    gmt20GaussianPotential_integral, smul_eq_mul, mul_one, mul_inv_cancel₀]
  exact pow_ne_zero _ (inv_ne_zero hρ.ne')

theorem referenceLatticeWardDilatedGaussian_radial (ρ : ℝ) (hρ : 0 < ρ)
    (x y : ℝ × ℝ) (hxy : momentumNorm x = momentumNorm y) :
    referenceLatticeWardDilatedGaussian ρ x = referenceLatticeWardDilatedGaussian ρ y := by
  unfold referenceLatticeWardDilatedGaussian
  congr 1
  apply gmt20GaussianPotential_radial
  simp only [Prod.smul_def, smul_eq_mul, momentumNorm_scale _ _ (inv_pos.mpr hρ), hxy]

theorem referenceLatticeWardDilatedGaussian_decay (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x,
      |referenceLatticeWardDilatedGaussian ρ x| ≤ C * Real.exp (-c * momentumNorm x) := by
  obtain ⟨C, c, hC, hc, hbound⟩ := gmt20GaussianPotential_decay
  refine ⟨ρ⁻¹ ^ 2 * C, c * ρ⁻¹, by positivity, by positivity, fun x => ?_⟩
  rw [referenceLatticeWardDilatedGaussian, abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hbound (ρ⁻¹ • x)) (sq_nonneg _)).trans_eq ?_
  simp only [Prod.smul_def, smul_eq_mul, momentumNorm_scale _ _ (inv_pos.mpr hρ)]
  ring_nf

/-- Keep the physical parameters and replace the potential by its normalized
dilation in the new momentum chart. -/
@[expose] noncomputable def referenceLatticeWardWithGaussianWidth
    (P : GMT20WardTorusParameters) (ρ : ℝ) (hρ : 0 < ρ) : GMT20WardTorusParameters :=
  { P with
    adaptedPotential := referenceLatticeWardDilatedGaussian ρ
    adaptedPotential_smooth := contDiff_const.mul (gmt20GaussianPotential_contDiff.comp
      (show ContDiff ℝ ∞ (fun x : ℝ × ℝ => ρ⁻¹ • x) from
        contDiff_id.const_smul ρ⁻¹))
    adaptedPotential_radial := referenceLatticeWardDilatedGaussian_radial ρ hρ
    adaptedPotential_decay := referenceLatticeWardDilatedGaussian_decay ρ hρ
    adaptedPotential_normalized := referenceLatticeWardDilatedGaussian_integral ρ hρ }

/-- The normalized dilation has the Fourier multiplier prescribed. -/
theorem referenceLatticeWardWithGaussianWidth_hasWidth
    (P : GMT20WardTorusParameters) (ρ : ℝ) (hρ : 0 < ρ) :
    ReferenceLatticeWardHasGaussianWidth (referenceLatticeWardWithGaussianWidth P ρ hρ) ρ := by
  intro p
  let f x := Complex.exp (-Complex.I * (momentumPairing (ρ • p) x : ℂ)) *
    (gmt20GaussianPotential x : ℂ)
  have hphase (x : ℝ × ℝ) : momentumPairing (ρ • p) (ρ⁻¹ • x) = momentumPairing p x := by
    simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  have hfun (x : ℝ × ℝ) :
      Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) *
          (referenceLatticeWardDilatedGaussian ρ x : ℂ) =
        ((ρ⁻¹ ^ 2 : ℝ) : ℂ) * f (ρ⁻¹ • x) := by
    simp only [f, hphase, referenceLatticeWardDilatedGaussian, Complex.ofReal_mul]
    ring
  unfold GMT20WardTorusParameters.adaptedPotentialFourier
  change (∫ x, Complex.exp (-Complex.I * (momentumPairing p x : ℂ)) *
      (referenceLatticeWardDilatedGaussian ρ x : ℂ)) = _
  simp_rw [hfun]
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg (μ := volume) f _
    (hR := (inv_pos.mpr hρ).le), referenceLatticeWard_finrank_plane,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀
      (pow_ne_zero _ (inv_ne_zero hρ.ne')), Complex.ofReal_one, one_mul]
  change (∫ x, f x) = _
  dsimp only [f]
  rw [gmt20GaussianPotential_fourier, referenceLatticeWardGaussianWidthWeight, Complex.ofReal_exp]
  congr 1
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero,
    zero_mul, add_zero, neg_zero, zero_sub]
  push_cast
  ring

end TiltedIsing.Impl.RG
