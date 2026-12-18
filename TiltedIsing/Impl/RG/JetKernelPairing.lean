-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingMeasure
import Mathlib.Tactic

/-!
# Density periodization and measure-integrated Fourier pairing
 The spectral density is
smooth in the `ContDiff ℝ ∞` sense and vanishes outside the central
chart. Its torus lift is its periodization. Reconstruction is absolutely
convergent before integration against an arbitrary integrable spectral
density; atomic measures are allowed. The inverse transform includes
`(2π)⁻²`, so multiplying this identity by `(2π)²` gives the manuscript's
unnormalized-density convention.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Periodization of an angular spectral density supported inside the
central chart. It is defined at all momenta, including outside the chart. -/
@[expose] noncomputable def jetDensityPeriodization (f : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : ℂ :=
  infraredCentralTorusLift (infraredUnitChart f)
    ![(q.1 / (2 * Real.pi) : UnitAddCircle),
      (q.2 / (2 * Real.pi) : UnitAddCircle)]

/-- Fourier series of the density's genuine periodization at arbitrary
momentum. No conservation selector is assigned by definition. -/
theorem jetDensityPeriodization_hasSum (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (q : ℝ × ℝ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        Complex.exp (Complex.I *
          (momentumPairing q ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)))
      (jetDensityPeriodization f q) := by
  have hg : ContDiff ℝ ∞ (infraredUnitChart f) :=
    hf.comp (by fun_prop [infraredUnitChart])
  have hs := renormalizedSmoothChart_coefficients_summable _ hg hz
  let F : C(UnitAddTorus (Fin 2), ℂ) :=
    ⟨_, infraredCentralTorusLift_continuous hg.continuous hz⟩
  have hh := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs
    ![(q.1 / (2 * Real.pi) : UnitAddCircle),
      (q.2 / (2 * Real.pi) : UnitAddCircle)]
  change HasSum (fun y => UnitAddTorus.mFourierCoeff
    (infraredCentralTorusLift (infraredUnitChart f)) y * _) _ at hh
  simp_rw [infraredUnitChart_fourierCoeff f hz, jetSampling_character] at hh
  exact hh

/-- Absolute convergence of the density's lattice inverse transform,
proved from smoothness rather than assumed in the pairing theorem. -/
theorem jetDensity_lattice_summable (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0) :
    Summable (fun y : Fin 2 → ℤ =>
      ‖shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ))‖) := by
  simpa only [momentumPairing, Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using
    (jetDensityPeriodization_hasSum f hf hz 0).summable.norm

/-- The measure-integrated Fourier identity. `Q` may include all
other momenta and the total Fermi momentum. The right side evaluates the
periodized smooth density at the momentum selected by the anchor sum.
Fubini follows from the absolute lattice bound just proved. -/
theorem jetDensity_measure_pairing {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        ∫ q, Complex.exp (Complex.I *
          (momentumPairing (Q q) ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * g q ∂μ)
      (∫ q, jetDensityPeriodization f (Q q) * g q ∂μ) := by
  let S := fun y : Fin 2 → ℤ =>
    shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ))
  let E := fun (y : Fin 2 → ℤ) (q : Ω) => Complex.exp (Complex.I *
    (momentumPairing (Q q) ((y 0 : ℝ), (y 1 : ℝ)) : ℂ))
  have hE (y : Fin 2 → ℤ) : Measurable (E y) := by
    exact (by fun_prop [momentumPairing] : Continuous (fun k : ℝ × ℝ =>
      Complex.exp (Complex.I *
        (momentumPairing k ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)))).measurable.comp hQ
  have hEn (y : Fin 2 → ℤ) (q : Ω) : ‖E y q‖ = 1 := by
    simp [E, Complex.norm_exp]
  have hs : Summable (fun y => ‖S y‖) := jetDensity_lattice_summable f hf hz
  have hh := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun y q => S y * (E y q * g q))
    (f := fun q => jetDensityPeriodization f (Q q) * g q)
    (fun y q => ‖S y‖ * ‖g q‖)
    (fun y => ((hE y).aestronglyMeasurable.mul hg.aestronglyMeasurable).const_mul _)
    (fun y => Filter.Eventually.of_forall fun q => by
      simp only [norm_mul, hEn, one_mul, le_refl])
    (Filter.Eventually.of_forall fun q => hs.mul_right ‖g q‖)
    (by simpa only [tsum_mul_right] using hg.norm.const_mul (∑' y, ‖S y‖))
    (Filter.Eventually.of_forall fun q => by
      simpa only [mul_assoc] using
        (jetDensityPeriodization_hasSum f hf hz (Q q)).mul_right (g q))
  simpa only [integral_const_mul] using hh

/-- On the low central chart, periodization evaluates the original density. -/
theorem jetDensityPeriodization_eq (f : ℝ × ℝ → ℂ)
    (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
    jetDensityPeriodization f q = f q := by
  have h := jetSmoothSymbol_latticeSeries f hf hz q hq
  simp_rw [jetSampling_character] at h
  exact (jetDensityPeriodization_hasSum f hf hz q).unique h

/-- The pairing statement on a low central-chart spectrum. This is the no-alias
specialization of the arbitrary-momentum periodization identity. -/
theorem jetDensity_measure_pairing_low {Ω : Type*} [MeasurableSpace Ω]
    (f : ℝ × ℝ → ℂ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x : Fin 2 → ℝ, (∃ i, 1 / 2 ≤ |x i|) → infraredUnitChart f x = 0)
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q)
    (μ : Measure Ω) (g : Ω → ℂ) (hg : Integrable g μ)
    (hchart : ∀ᵐ q ∂μ, ‖Q q‖ ≤ Real.pi) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation f (-(y 0 : ℝ), -(y 1 : ℝ)) *
        ∫ q, Complex.exp (Complex.I *
          (momentumPairing (Q q) ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * g q ∂μ)
      (∫ q, f (Q q) * g q ∂μ) := by
  have he : (∫ q, jetDensityPeriodization f (Q q) * g q ∂μ) =
      ∫ q, f (Q q) * g q ∂μ := by
    apply integral_congr_ae
    filter_upwards [hchart] with q hq
    rw [jetDensityPeriodization_eq f hf hz _ hq]
  rw [← he]
  exact jetDensity_measure_pairing f hf hz Q hQ μ g hg

end TiltedIsing.Impl.RG
