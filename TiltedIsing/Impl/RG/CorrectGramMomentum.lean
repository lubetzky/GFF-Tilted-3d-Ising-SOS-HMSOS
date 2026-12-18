-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FatPatternResidualGram
public import TiltedIsing.Impl.RG.CorrectFastCovariance
import Mathlib.Tactic

/-! # Actual normalized momentum space for the cutoff Gram bound

See the proof of Lemma 5.9 [`lem:correct-gram`]. All kernels use the frozen symbol and the cutoff.
-/

public section
open Classical MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace TiltedIsing.Impl.RG

instance fatPatternMomentumMeasure_isProbabilityMeasure : IsProbabilityMeasure fatPatternMomentumMeasure where
  measure_univ := by
    rw [fatPatternMomentumMeasure, Measure.smul_apply, Measure.restrict_apply_univ]
    simp only [momentumSquare, Measure.prod_prod, Real.volume_Icc, sub_neg_eq_add, ← two_mul]
    rw [smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    convert ENNReal.ofReal_one using 1
    congr 1
    field_simp [Real.pi_ne_zero]

/-- The normalized inverse transform is integration against the actual
probability measure `dk/(2π)²` on the source momentum square. -/
theorem normalizedFourierInverse_eq_momentumIntegral (m : ℝ × ℝ → ℂ) (x : ℤ × ℤ) :
    normalizedFourierInverse m x =
      ∫ k, m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
        ∂fatPatternMomentumMeasure := by
  have hs : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
  rw [normalizedFourierInverse]
  have he : (fun k : ℝ × ℝ => if k ∈ momentumSquare then m k *
      Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) else 0) =
      momentumSquare.indicator (fun k => m k *
        Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := rfl
  rw [he, integral_indicator hs, fatPatternMomentumMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

/-- Unit-modulus character used for both white and interior black vectors. -/
@[expose] noncomputable def correctGramCharacter (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))

theorem correctGramCharacter_norm (x : ℤ × ℤ) (k : ℝ × ℝ) :
    ‖correctGramCharacter x k‖ = 1 := by
  unfold correctGramCharacter
  exact Complex.norm_exp_I_mul_ofReal _

theorem correctGramCharacter_memLp (x : ℤ × ℤ) :
    MemLp (correctGramCharacter x) 2 fatPatternMomentumMeasure := by
  apply MemLp.of_bound (by fun_prop [correctGramCharacter]) 1
  exact Filter.Eventually.of_forall (fun k => (correctGramCharacter_norm x k).le)

theorem correctGramInterior_memLp (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    MemLp (fun k => correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ))
      2 fatPatternMomentumMeasure := by
  apply MemLp.of_bound (by
    have hc := D.chi_smooth.continuous
    fun_prop [correctGramCharacter]) 1
  filter_upwards [] with k
  rw [norm_mul, correctGramCharacter_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (D.chi_range k).2)]
  linarith [(D.chi_range k).1]

/-- The white Fourier vector has norm one. -/
theorem correctGramCharacter_toLp_norm (x : ℤ × ℤ) :
    ‖(correctGramCharacter_memLp x).toLp (correctGramCharacter x)‖ = 1 := by
  have h := infraredGram_toLp_norm_sq (correctGramCharacter_memLp x)
  have hi : (∫ k, ‖correctGramCharacter x k‖ ^ 2 ∂fatPatternMomentumMeasure) = 1 := by
    simp only [correctGramCharacter_norm, one_pow]
    simp
  rw [hi] at h
  nlinarith [norm_nonneg ((correctGramCharacter_memLp x).toLp (correctGramCharacter x))]

/-- The interior Fourier vector has norm at most one, because the source
multiplier `1-χ_d` lies in `[0,1]`. -/
theorem correctGramInterior_toLp_norm (D : FirstIntegrationCutoff) (x : ℤ × ℤ) :
    ‖(correctGramInterior_memLp D x).toLp
      (fun k => correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ))‖ ≤ 1 := by
  have h := infraredGram_toLp_norm_sq (correctGramInterior_memLp D x)
  have hi : (∫ k, ‖correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ)‖ ^ 2
      ∂fatPatternMomentumMeasure) ≤ 1 := by
    calc
      _ ≤ ∫ _k : ℝ × ℝ, (1 : ℝ) ∂fatPatternMomentumMeasure := by
        apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm (correctGramInterior_memLp D x).aestronglyMeasurable).mp (correctGramInterior_memLp D x))
          (integrable_const 1)
        filter_upwards [] with k
        rw [norm_mul, correctGramCharacter_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (D.chi_range k).2)]
        nlinarith [(D.chi_range k).1, (D.chi_range k).2]
      _ = 1 := by simp
  nlinarith [norm_nonneg ((correctGramInterior_memLp D x).toLp
    (fun k => correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ)))]

/-- The same white Fourier vectors pair with the actual interior
transformed black covariance `K g₀ = 1-χ_d`. -/
theorem correctGramInterior_inner (D : FirstIntegrationCutoff) (x y : ℤ × ℤ) :
    ⟪(correctGramCharacter_memLp y).toLp (correctGramCharacter y),
      (correctGramInterior_memLp D x).toLp
        (fun k => correctGramCharacter x k * ((1 - D.chi k : ℝ) : ℂ))⟫_ℂ =
      correctFastCovarianceKernel D x y := by
  rw [correctFastCovariance_kernel, ← identityMinusCutoffKernel_fourier,
    normalizedFourierInverse_eq_momentumIntegral, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(correctGramCharacter_memLp y).coeFn_toLp,
    (correctGramInterior_memLp D x).coeFn_toLp] with k hky hkx
  rw [hky, hkx, RCLike.inner_apply']
  simp only [correctGramCharacter, map_mul, ← Complex.exp_conj]
  simp only [Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rw [show (Complex.exp (-(Complex.I * ((k.1 * y.1 + k.2 * y.2 : ℝ) : ℂ))) *
      (Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) * ((1 - D.chi k : ℝ) : ℂ))) =
      ((1 - D.chi k : ℝ) : ℂ) * Complex.exp
        (-(Complex.I * ((k.1 * y.1 + k.2 * y.2 : ℝ) : ℂ)) +
          Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) by rw [Complex.exp_add]; ring]
  congr 2
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

end TiltedIsing.Impl.RG
