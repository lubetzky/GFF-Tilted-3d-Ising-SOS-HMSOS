-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSampling
public import TiltedIsing.Impl.RG.JetKernelLowFunctions
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Measure-integrated sampling

Step 1 of the proof of Proposition 5.12 [`st:first-external`]; §5.4.1 [`sec:infrared-scales`].
The spectral measure need not have a Lebesgue density. Absolute
summability is established before integrating the Fourier series.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- Sampling at a fixed real offset is absolutely summable. -/
theorem jetSampling_summable (D : InfraredShellData) (h : ℕ) (z : ℝ × ℝ) :
    Summable (fun y : Fin 2 → ℤ =>
      ‖shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        (z - ((y 0 : ℝ), (y 1 : ℝ)))‖) := by
  have hh := (jetSampling_planeWave D h z 0 (by simp [Real.pi_pos.le])).summable
  simpa [UnitAddTorus.mFourier, fourier_apply] using hh.norm

/-- The sampling identity integrated against an arbitrary integrable spectral density.
The support premise selects the low chart; the cutoff is retained here,
so this identity also applies to spectra not contained in its plateau. -/
theorem jetSampling_integral_comp {Ω : Type*} [MeasurableSpace Ω]
    (Q : Ω → ℝ × ℝ) (hQ : Measurable Q) (D : InfraredShellData) (h : ℕ) (z : ℝ × ℝ)
    (μ : Measure Ω) (f : Ω → ℂ) (hf : Integrable f μ)
    (hsupp : ∀ᵐ q ∂μ, ‖Q q‖ ≤ Real.pi) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        (z - ((y 0 : ℝ), (y 1 : ℝ))) *
        ∫ q, UnitAddTorus.mFourier y
          ![((Q q).1 / (2 * Real.pi) : UnitAddCircle),
            ((Q q).2 / (2 * Real.pi) : UnitAddCircle)] * f q ∂μ)
      (∫ q, (renormalizedExternalCutoff D h (Q q) *
        Complex.exp (Complex.I * (momentumPairing (Q q) z : ℂ))) * f q ∂μ) := by
  let S := fun y : Fin 2 → ℤ =>
    shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
      (z - ((y 0 : ℝ), (y 1 : ℝ)))
  let E := fun (y : Fin 2 → ℤ) (q : Ω) =>
    UnitAddTorus.mFourier y
      ![((Q q).1 / (2 * Real.pi) : UnitAddCircle),
        ((Q q).2 / (2 * Real.pi) : UnitAddCircle)]
  have hE (y : Fin 2 → ℤ) : Measurable (E y) := by
    have hc : Continuous (fun q : ℝ × ℝ => UnitAddTorus.mFourier y
      ![(q.1 / (2 * Real.pi) : UnitAddCircle),
        (q.2 / (2 * Real.pi) : UnitAddCircle)]) := by fun_prop
    exact hc.measurable.comp hQ
  have hEn (y : Fin 2 → ℤ) (q : Ω) : ‖E y q‖ ≤ 1 := by
    exact ((UnitAddTorus.mFourier y).norm_coe_le_norm _).trans_eq
      (UnitAddTorus.mFourier_norm (n := y))
  have hs : Summable (fun y => ‖S y‖) := jetSampling_summable D h z
  have hh := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := fun y q => S y * (E y q * f q))
    (f := fun q => (renormalizedExternalCutoff D h (Q q) *
      Complex.exp (Complex.I * (momentumPairing (Q q) z : ℂ))) * f q)
    (fun y q => ‖S y‖ * ‖f q‖)
    (fun y => ((hE y).aestronglyMeasurable.mul hf.aestronglyMeasurable).const_mul _)
    (fun y => Filter.Eventually.of_forall fun q => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right (hEn y q) (norm_nonneg _)).trans_eq (one_mul _))
        (norm_nonneg _))
    (Filter.Eventually.of_forall fun q => hs.mul_right ‖f q‖)
    (by simpa only [tsum_mul_right] using hf.norm.const_mul (∑' y, ‖S y‖))
    (by
      filter_upwards [hsupp] with q hq
      simpa only [mul_assoc] using (jetSampling_planeWave D h z (Q q) hq).mul_right (f q))
  simpa only [integral_const_mul] using hh

/-- The lattice Fourier-series convention agrees with the angular phase. -/
theorem jetSampling_character (q : ℝ × ℝ) (y : Fin 2 → ℤ) :
    UnitAddTorus.mFourier y
      ![(q.1 / (2 * Real.pi) : UnitAddCircle),
        (q.2 / (2 * Real.pi) : UnitAddCircle)] =
      Complex.exp (Complex.I * (momentumPairing q ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, fourier_coe_apply, div_one]
  rw [← Complex.exp_add]
  congr 1
  simp only [momentumPairing, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div]
  field_simp
  <;> push_cast <;> ring

/-- Signed real coordinates of a spectral momentum. -/
@[expose] def jetSignedCoordinates (α : Fin 4) (q : ℂ) : ℝ × ℝ :=
  (jetLabelSign α * q.re, jetLabelSign α * q.im)

/-- The black/white sign changes neither coordinate bound. -/
theorem jetSignedCoordinates_norm_le (α : Fin 4) (q : ℂ) :
    ‖jetSignedCoordinates α q‖ ≤ ‖q‖ := by
  rw [Prod.norm_def]
  unfold jetSignedCoordinates jetLabelSign
  split_ifs <;> apply max_le
  all_goals first
    | simpa using Complex.abs_re_le_norm q
    | simpa using Complex.abs_im_le_norm q

/-- The signed coordinate phase is exactly the low-function phase. -/
theorem jetSignedCoordinates_pairing (α : Fin 4) (q z : ℂ) :
    momentumPairing (jetSignedCoordinates α q) (z.re, z.im) =
      jetLabelSign α * inner ℝ q z := by
  simp [momentumPairing, jetSignedCoordinates, 
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  <;> ring

/-- The sampling identity for an arbitrary low function, including atomic spectral
measures and arbitrary real interpolation points. -/
theorem JetLowFunction.sampling {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (h : ℕ)
    (hR : R ≤ 2 * infraredScale D h) (hchart : R ≤ Real.pi) (z : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        ((z.re, z.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ)) (φ.value z) := by
  have hQ : Measurable (jetSignedCoordinates α) := by
    unfold jetSignedCoordinates
    fun_prop
  have hh := jetSampling_integral_comp (jetSignedCoordinates α) hQ D h (z.re, z.im)
    φ.spectralMeasure φ.density φ.density_integrable
    (by filter_upwards [φ.support] with q hq
        exact (jetSignedCoordinates_norm_le α q).trans (hq.trans hchart))
  simp_rw [jetSampling_character] at hh
  have he (y : Fin 2 → ℤ) :
      (∫ q, Complex.exp (Complex.I * (momentumPairing (jetSignedCoordinates α q)
        ((y 0 : ℝ), (y 1 : ℝ)) : ℂ)) * φ.density q ∂φ.spectralMeasure) =
        φ.value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ) := by
    rw [φ.value_eq_integral_phase]
    congr 1
    funext q
    rw [← jetSignedCoordinates_pairing]
  simp_rw [he] at hh
  convert hh using 1
  rw [φ.value_eq_integral_phase]
  apply integral_congr_ae
  filter_upwards [φ.support] with q hq
  rw [renormalizedExternalCutoff_one D h _
    ((jetSignedCoordinates_norm_le α q).trans (hq.trans hR)), one_mul,
    jetSignedCoordinates_pairing]

end TiltedIsing.Impl.RG
