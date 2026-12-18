-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSymbolDecay
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Scaling the actual shell Fourier interpolation -/

public section
open MeasureTheory
open scoped ContDiff
namespace TiltedIsing.Impl.RG

/-- Exact two-dimensional change of variables for the shell normalization
`a(q)=s m(sq)` in the proof of Lemma 5.18 [`lem:infrared-covariance`]. -/
theorem shellInverseFourierInterpolation_rescale
    (m : ℝ × ℝ → ℂ) (s : ℝ) (hs : 0 < s) (x : ℝ × ℝ) :
    shellInverseFourierInterpolation m x =
      (s : ℂ) * shellInverseFourierInterpolation
        (fun q => (s : ℂ) * m (s • q)) (s • x) := by
  let F := fun q => m q * Complex.exp (Complex.I * (momentumPairing q x : ℂ))
  have hscale := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) F s
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs))] at hscale
  have hphase (q : ℝ × ℝ) : momentumPairing (s • q) x = momentumPairing q (s • x) := by
    change (s * q.1) * x.1 + (s * q.2) * x.2 = q.1 * (s * x.1) + q.2 * (s * x.2)
    ring
  have hF : (fun q => ((s : ℂ) * m (s • q)) *
      Complex.exp (Complex.I * (momentumPairing q (s • x) : ℂ))) = fun q => (s : ℂ) * F (s • q) := by
    funext q
    simp only [F, hphase]
    ring
  simp only [shellInverseFourierInterpolation]
  rw [hF, integral_const_mul]
  change _ = (s : ℂ) * (((2 * Real.pi) ^ 2 : ℝ)⁻¹ •
    ((s : ℂ) * ∫ q, F (s • q)))
  rw [hscale]
  simp only [RCLike.real_smul_eq_coe_mul, Complex.ofReal_inv, Complex.ofReal_pow]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  simp only [F]
  push_cast
  simp only [Measure.volume_eq_prod]
  field_simp [hsC]
  ring
  rfl

/-- Exact rescaling of the actual nonlinear shell interpolation. -/
theorem shellCovarianceInterpolation_eq_rescaled (D : InfraredShellData) (j : ℕ)
    (flavor : Fin 2) (x : ℝ × ℝ) :
    shellCovarianceInterpolation D j flavor x =
      (infraredScale D j : ℂ) * shellInverseFourierInterpolation
        (rescaledShellMultiplier D j flavor) (infraredScale D j • x) := by
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  exact shellInverseFourierInterpolation_rescale (shellMultiplier D j flavor)
    (infraredScale D j) hs x

end TiltedIsing.Impl.RG
