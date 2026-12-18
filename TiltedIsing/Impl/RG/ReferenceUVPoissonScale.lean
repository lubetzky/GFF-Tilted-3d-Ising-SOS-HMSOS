-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPoisson
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic

/-! # Rescaling the shifted Poisson formula to physical torus units -/

public section
open MeasureTheory
open scoped SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG

/-- Fourier coefficient of a scaled, phase-shifted planar multiplier.
The sign of the image argument reflects the negative phase in the
torus Fourier sum and the positive phase in the planar inverse transform. -/
theorem referenceUV_sampled_fourier_apply
    (m : (ℝ × ℝ) → ℂ) (L : ℝ) (hL : 0 < L) (x : ℝ × ℝ)
    (f : 𝓢(ReferenceSamplingPlane, ℂ))
    (hf : ∀ q : Fin 2 → ℝ,
      f (WithLp.toLp 2 q) =
        m ((2 * Real.pi / L) • (q 0, q 1)) *
          Complex.exp (-Complex.I * (momentumPairing ((2 * Real.pi / L) • (q 0, q 1)) x : ℝ)))
    (n : Fin 2 → ℤ) :
    𝓕 f (referenceLatticePoint n) =
      (L : ℂ) ^ 2 * shellInverseFourierInterpolation m
        (-(x + (L * (n 0 : ℝ), L * (n 1 : ℝ)))) := by
  let r : ℝ := 2 * Real.pi / L
  let y : ℝ × ℝ := -(x + (L * (n 0 : ℝ), L * (n 1 : ℝ)))
  let G : (ℝ × ℝ) → ℂ := fun q =>
    m q * Complex.exp (Complex.I * (momentumPairing q y : ℝ))
  have hr : 0 < r := div_pos (by positivity) hL
  have htransform : 𝓕 f (referenceLatticePoint n) =
      ∫ q : ℝ × ℝ, G (r • q) ∂(volume.prod volume) := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    rw [← (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding
      (fun q : ReferenceSamplingPlane =>
        Complex.exp ((↑(-2 * Real.pi * inner ℝ q (referenceLatticePoint n)) : ℂ) * Complex.I) • f q)]
    rw [← (measurePreserving_finTwoArrow (volume : Measure ℝ)).integral_comp
      MeasurableEquiv.finTwoArrow.measurableEmbedding (fun q : ℝ × ℝ => G (r • q))]
    apply integral_congr_ae
    filter_upwards with q
    simp only [hf, referenceLatticePoint, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, smul_eq_mul, G, y, r,
      PiLp.toLp_apply, MeasurableEquiv.finTwoArrow_apply, MeasurableEquiv.piFinTwo_apply]
    rw [mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    push_cast
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
    ring
  rw [htransform, Measure.integral_comp_smul_of_nonneg _ _ _ (hR := hr.le)]
  unfold shellInverseFourierInterpolation
  change _ = (L : ℂ) ^ 2 * ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
    ∫ q : ℝ × ℝ, G q ∂(volume.prod volume))
  have hdim : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [hdim]
  have hcoef : (r ^ 2)⁻¹ = L ^ 2 * ((2 * Real.pi) ^ 2)⁻¹ := by
    dsimp [r]
    field_simp
  rw [hcoef, mul_smul, Complex.real_smul, Complex.ofReal_pow]

end TiltedIsing.Impl.RG
