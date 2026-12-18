-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.Packet
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Fast covariance of an interior transformed black field

The source identity is §5.3 [`sec:first-integration`]. The cutoff, fast multiplier,
Kasteleyn symbol, and normalized inverse Fourier transform are reused from `Packet` and
`DefsCore`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

private noncomputable def covarianceFrequencyIntegrand (m : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (((m : ℝ) * t : ℝ) : ℂ))

private theorem covariance_frequency_integral (m : ℤ) :
    ∫ t in -Real.pi..Real.pi, covarianceFrequencyIntegrand m t =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst m
    simp [covarianceFrequencyIntegrand, intervalIntegral.integral_const]
    ring
  · let c : ℂ := (m : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have hexp (t : ℝ) : covarianceFrequencyIntegrand m t = Complex.exp (c * t) := by
      change Complex.exp (Complex.I * (((m : ℝ) * t : ℝ) : ℂ)) =
        Complex.exp (c * (t : ℂ))
      apply congrArg Complex.exp
      dsimp [c]
      push_cast
      ring
    have hplus : Complex.exp (c * (Real.pi : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show c * (Real.pi : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by
        dsimp [c]; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    have hminus : Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show c * ((-Real.pi : ℝ) : ℂ) = (m : ℂ) * (-(Real.pi * Complex.I)) by
        dsimp [c]; push_cast; ring, Complex.exp_int_mul, Complex.exp_neg_pi_mul_I]
    calc
      ∫ t in -Real.pi..Real.pi, covarianceFrequencyIntegrand m t =
          ∫ t in -Real.pi..Real.pi, Complex.exp (c * t) := by
            apply intervalIntegral.integral_congr
            intro t ht
            exact hexp t
      _ = (Complex.exp (c * (Real.pi : ℂ)) -
          Complex.exp (c * ((-Real.pi : ℝ) : ℂ))) / c := integral_exp_mul_complex hc
      _ = 0 := by rw [hplus, hminus]; simp
      _ = (if m = 0 then (2 * Real.pi : ℂ) else 0) := by simp [hm]

private theorem covariance_frequency_integral_Icc (m : ℤ) :
    ∫ t in Set.Icc (-Real.pi) Real.pi, covarianceFrequencyIntegrand m t ∂volume =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (μ := volume) (by linarith [Real.pi_pos])]
  exact covariance_frequency_integral m

private noncomputable def covarianceMonomialIntegrand (x : ℤ × ℤ)
    (k : ℝ × ℝ) : ℂ := by
  classical
  exact if k ∈ momentumSquare then
    Complex.exp (Complex.I *
      ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))
  else 0

private theorem covarianceMonomial_integral (x : ℤ × ℤ) :
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k : ℝ × ℝ, covarianceMonomialIntegrand x k ∂(volume.prod volume) =
      if x = (0, 0) then 1 else 0 := by
  classical
  have hsquare : MeasurableSet momentumSquare := measurableSet_Icc.prod measurableSet_Icc
  have hindicator : covarianceMonomialIntegrand x = momentumSquare.indicator
      (fun k : ℝ × ℝ => Complex.exp (Complex.I *
        ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))) := by
    funext k
    simp [covarianceMonomialIntegrand, Set.indicator]
  rw [hindicator, MeasureTheory.integral_indicator hsquare]
  have hfactor :
      ∫ k : ℝ × ℝ in momentumSquare,
        Complex.exp (Complex.I *
          ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))
          ∂(volume.prod volume) =
        (∫ t in Set.Icc (-Real.pi) Real.pi,
          covarianceFrequencyIntegrand x.1 t ∂volume) *
        (∫ t in Set.Icc (-Real.pi) Real.pi,
          covarianceFrequencyIntegrand x.2 t ∂volume) := by
    have hexp (k : ℝ × ℝ) :
        Complex.exp (Complex.I *
            ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((x.1 : ℝ) * k.1 : ℂ)) *
            Complex.exp (Complex.I * ((x.2 : ℝ) * k.2 : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [show momentumSquare = Set.Icc (-Real.pi) Real.pi ×ˢ
        Set.Icc (-Real.pi) Real.pi by rfl]
    rw [show (fun k : ℝ × ℝ => Complex.exp (Complex.I *
        ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))) =
        (fun k => Complex.exp (Complex.I * ((x.1 : ℝ) * k.1 : ℂ)) *
          Complex.exp (Complex.I * ((x.2 : ℝ) * k.2 : ℂ))) by
            funext k; exact hexp k]
    simpa [covarianceFrequencyIntegrand] using
      (setIntegral_prod_mul
        (fun t : ℝ => Complex.exp (Complex.I * ((x.1 : ℝ) * t : ℂ)))
        (fun t : ℝ => Complex.exp (Complex.I * ((x.2 : ℝ) * t : ℂ)))
        (Set.Icc (-Real.pi) Real.pi) (Set.Icc (-Real.pi) Real.pi))
  rw [hfactor]
  by_cases h₁ : x.1 = 0
  · by_cases h₂ : x.2 = 0
    · rw [covariance_frequency_integral_Icc, covariance_frequency_integral_Icc]
      have hx : x = (0, 0) := Prod.ext h₁ h₂
      simp only [if_pos h₁, if_pos h₂, hx]
      rw [Complex.real_smul]
      push_cast
      field_simp [Real.pi_ne_zero]
    · rw [covariance_frequency_integral_Icc, covariance_frequency_integral_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₂ (congrArg Prod.snd hx)
      simp [h₁, h₂, hx]
  · by_cases h₂ : x.2 = 0
    · rw [covariance_frequency_integral_Icc, covariance_frequency_integral_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₁ (congrArg Prod.fst hx)
      simp [h₁, h₂, hx]
    · rw [covariance_frequency_integral_Icc, covariance_frequency_integral_Icc]
      have hx : x ≠ (0, 0) := by
        intro hx
        exact h₁ (congrArg Prod.fst hx)
      simp [h₁, h₂, hx]

/-- The inverse Fourier transform of the constant multiplier is the Kronecker delta on
`ℤ²`, with the normalized square convention of `normalizedFourierInverse` (§5.3 [`sec:first-integration`]). -/
theorem normalizedFourierInverse_one (x : ℤ × ℤ) :
    normalizedFourierInverse (fun _ : ℝ × ℝ => (1 : ℂ)) x =
      if x = (0, 0) then 1 else 0 := by
  classical
  unfold normalizedFourierInverse
  calc
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ,
          (if k ∈ momentumSquare then
            (1 : ℂ) * Complex.exp
              (Complex.I * ((k.1 * (x.1 : ℝ) + k.2 * (x.2 : ℝ) : ℝ) : ℂ))
          else 0) ∂(volume.prod volume) =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k : ℝ × ℝ, covarianceMonomialIntegrand x k ∂(volume.prod volume) := by
          apply congrArg (fun f : (ℝ × ℝ) → ℂ =>
            (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • ∫ k, f k ∂(volume.prod volume))
          funext k
          by_cases hk : k ∈ momentumSquare <;>
            simp [covarianceMonomialIntegrand, hk]
    _ = if x = (0, 0) then 1 else 0 := covarianceMonomial_integral x

private noncomputable def covarianceFourierIntegrand (m : ℝ × ℝ → ℂ)
    (x : ℤ × ℤ) (k : ℝ × ℝ) : ℂ := by
  classical
  exact if k ∈ momentumSquare then
    m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))
  else 0

private theorem covarianceFourierIntegrand_integrable (m : ℝ × ℝ → ℂ)
    (hm : Continuous m) (x : ℤ × ℤ) :
    Integrable (covarianceFourierIntegrand m x) (volume.prod volume) := by
  classical
  have hsquare : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hmeas : MeasurableSet momentumSquare := hsquare.measurableSet
  have hcont : Continuous fun k : ℝ × ℝ =>
      m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)) := by
    fun_prop
  have hOn : IntegrableOn
      (fun k : ℝ × ℝ =>
        m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ)))
      momentumSquare (volume.prod volume) := hcont.continuousOn.integrableOn_compact hsquare
  have hIndicator : Integrable
      (Set.indicator momentumSquare
        (fun k : ℝ × ℝ =>
          m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))))
      (volume.prod volume) := (integrable_indicator_iff hmeas).2 hOn
  have hEq : covarianceFourierIntegrand m x = Set.indicator momentumSquare
      (fun k : ℝ × ℝ =>
        m k * Complex.exp (Complex.I * ((k.1 * x.1 + k.2 * x.2 : ℝ) : ℂ))) := by
    funext k
    by_cases hk : k ∈ momentumSquare <;>
      simp [covarianceFourierIntegrand, hk, Set.indicator]
  rw [hEq]
  exact hIndicator

private theorem normalizedFourierInverse_sub (f g : ℝ × ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (x : ℤ × ℤ) :
    normalizedFourierInverse (fun k => f k - g k) x =
      normalizedFourierInverse f x - normalizedFourierInverse g x := by
  classical
  have hfInt := covarianceFourierIntegrand_integrable f hf x
  have hgInt := covarianceFourierIntegrand_integrable g hg x
  have hpt : covarianceFourierIntegrand (fun k => f k - g k) x =
      fun k => covarianceFourierIntegrand f x k - covarianceFourierIntegrand g x k := by
    funext k
    by_cases hk : k ∈ momentumSquare
    · simp [covarianceFourierIntegrand, hk]
      ring
    · simp [covarianceFourierIntegrand, hk]
  unfold normalizedFourierInverse
  change (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
      ∫ k, covarianceFourierIntegrand (fun k => f k - g k) x k ∂(volume.prod volume) =
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k, covarianceFourierIntegrand f x k ∂(volume.prod volume) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) •
        ∫ k, covarianceFourierIntegrand g x k ∂(volume.prod volume)
  rw [hpt, MeasureTheory.integral_sub hfInt hgInt, smul_sub]

/-- The Fourier transform of the cutoff in the convention of `normalizedFourierInverse`. -/
noncomputable def cutoffFourierKernel (D : FirstIntegrationCutoff)
    (z : ℤ × ℤ) : ℂ :=
  normalizedFourierInverse (fun k => (D.chi k : ℂ)) z

/-- The Kronecker delta on `ℤ²`, viewed as a complex-valued kernel. -/
def latticeKroneckerDelta (z : ℤ × ℤ) : ℂ :=
  if z = (0, 0) then 1 else 0

/-- On the momentum square, multiplication of the fast multiplier by the Kasteleyn symbol
cancels the symbol and leaves `1 - χ_d` (§5.3 [`sec:first-integration`]). At a liquid zero the cutoff is one,
so this identity also holds there without dividing by zero. -/
theorem correctFastCovariance_symbol (D : FirstIntegrationCutoff)
    (k : ℝ × ℝ) (hk : k ∈ momentumSquare) :
    kasteleynSymbol D.weights k * firstIntegrationFastMultiplier D k =
      ((1 - D.chi k : ℝ) : ℂ) := by
  by_cases hμ : kasteleynSymbol D.weights k = 0
  · have hroot := (kasteleynSymbol_zero_iff_liquidRoots D.weights k hk).mp hμ
    have hchi : D.chi k = 1 := by
      apply D.chi_one
      rcases hroot with hroot | hroot
      · left
        rw [hroot]
        simp [momentumNorm]
        exact D.d.2
      · right
        rw [hroot]
        simp [momentumNorm]
        exact D.d.2
    simp [hμ, hchi]
  · unfold firstIntegrationFastMultiplier
    field_simp [hμ]

/-- The kernel of the transformed covariance `K g₀`, with the kernel convention of
`normalizedFourierInverse` (§5.3 [`sec:first-integration`]). -/
noncomputable def correctFastCovarianceKernel (D : FirstIntegrationCutoff)
    (x y : ℤ × ℤ) : ℂ :=
  normalizedFourierInverse
    (fun k => kasteleynSymbol D.weights k * firstIntegrationFastMultiplier D k)
    (x - y)

/-- The inverse-Fourier kernel of `1 - χ_d`, i.e. the identity kernel minus the inverse
Fourier transform of the cutoff in the source formula (§5.3 [`sec:first-integration`]). -/
noncomputable def identityMinusCutoffKernel (D : FirstIntegrationCutoff)
    (z : ℤ × ℤ) : ℂ :=
  latticeKroneckerDelta z - cutoffFourierKernel D z

/-- Fourier linearity identifies the inverse transform of `1 - χ_d` with the literal lattice
Kronecker delta minus the inverse transform of `χ_d` (§5.3 [`sec:first-integration`]). -/
theorem identityMinusCutoffKernel_fourier (D : FirstIntegrationCutoff)
    (z : ℤ × ℤ) :
    normalizedFourierInverse (fun k => ((1 - D.chi k : ℝ) : ℂ)) z =
      identityMinusCutoffKernel D z := by
  have hcont : Continuous fun k : ℝ × ℝ => (D.chi k : ℂ) :=
    Complex.continuous_ofReal.comp D.chi_smooth.continuous
  have hsub := normalizedFourierInverse_sub
    (fun _ : ℝ × ℝ => (1 : ℂ)) (fun k => (D.chi k : ℂ)) continuous_const hcont z
  have hfun : (fun k : ℝ × ℝ => ((1 - D.chi k : ℝ) : ℂ)) =
      (fun k => (1 : ℂ) - (D.chi k : ℂ)) := by
    funext k
    push_cast
    ring
  rw [hfun, hsub, normalizedFourierInverse_one]
  rfl

/-- The kernel of `K g₀` is the inverse-Fourier kernel of `1 - χ_d` at displacement `x-y`
(§5.3 [`sec:first-integration`]). -/
theorem correctFastCovariance_kernel (D : FirstIntegrationCutoff)
    (x y : ℤ × ℤ) :
    correctFastCovarianceKernel D x y = identityMinusCutoffKernel D (x - y) := by
  unfold correctFastCovarianceKernel
  rw [← identityMinusCutoffKernel_fourier]
  unfold normalizedFourierInverse
  apply congrArg (fun z : ℂ => (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • z)
  apply MeasureTheory.integral_congr_ae
  filter_upwards with k
  by_cases hk : k ∈ momentumSquare
  · simp [hk, correctFastCovariance_symbol D k hk]
  · simp [hk]

/-- `eq:correct-fast-covariance`: the kernel of the interior transformed black field against
the white field is the identity kernel minus the cutoff kernel (§5.3 [`sec:first-integration`]). -/
theorem correctFastCovariance (D : FirstIntegrationCutoff) (x y : ℤ × ℤ) :
    correctFastCovarianceKernel D x y = identityMinusCutoffKernel D (x - y) :=
  correctFastCovariance_kernel D x y

/-! ### Statement — `eq:correct-fast-covariance`

Lean statement, verbatim:

```lean
theorem correctFastCovariance (D : FirstIntegrationCutoff)
    (x y : ℤ × ℤ) :
    correctFastCovarianceKernel D x y = identityMinusCutoffKernel D (x - y)
```

- First-integration cutoff and determinant convention: `D : FirstIntegrationCutoff` contains
  `χ_d`, the liquid weights, and the fast multiplier convention.
- Interior transformed black and white locations `x,y`: the two kernel arguments.
- Source symbol identity `K g₀ = 1 - χ_d`: proved by the helper
  `correctFastCovariance_symbol`, multiplied on the momentum square where the normalized
  Fourier transform is integrated.
- Kernel identity at displacement `x-y`: the conclusion of `correctFastCovariance`.
- `δ_xy - checkχ_d(x-y)`: `identityMinusCutoffKernel` is the inverse-Fourier kernel of
  `1 - χ_d`; the Fourier-linearity helper identifies it with
  `latticeKroneckerDelta (x-y) - cutoffFourierKernel D (x-y)`, retaining the source's nonlocal
  cutoff term instead of replacing it by a scalar.
-/

end TiltedIsing.Impl.RG

