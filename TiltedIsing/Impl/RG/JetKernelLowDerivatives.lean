-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSamplingMeasure
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-!
# Derivatives remain low functions

§5.4.1 [`sec:infrared-scales`]. Differentiating a
low function multiplies its spectral density and preserves its support.
-/

public section
open Classical MeasureTheory
open scoped BigOperators ContDiff
namespace TiltedIsing.Impl.RG

/-- The directional Fourier multiplier with the label's Fourier sign. -/
@[expose] noncomputable def jetDirectionalMultiplier (α : Fin 4) (u q : ℂ) : ℂ :=
  Complex.I * ((jetLabelSign α * inner ℝ q u : ℝ) : ℂ)

/-- A directional multiplier has the usual momentum-times-direction bound. -/
theorem jetDirectionalMultiplier_norm_le (α : Fin 4) (u q : ℂ) :
    ‖jetDirectionalMultiplier α u q‖ ≤ ‖q‖ * ‖u‖ := by
  have hsign : |jetLabelSign α| = 1 := by unfold jetLabelSign; split_ifs <;> norm_num
  rw [jetDirectionalMultiplier, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_mul, hsign, one_mul]
  exact abs_real_inner_le_norm q u

/-- The first directional spectral moment is integrable for every low function. -/
theorem JetLowFunction.directional_integrable {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (u : ℂ) :
    Integrable (fun q => jetDirectionalMultiplier α u q * φ.density q) φ.spectralMeasure := by
  apply (φ.density_integrable.norm.const_mul (|R| * ‖u‖)).mono'
  · exact ((by unfold jetDirectionalMultiplier; fun_prop : Continuous (jetDirectionalMultiplier α u)).aestronglyMeasurable.mul
      φ.density_integrable.aestronglyMeasurable)
  · filter_upwards [φ.support] with q hq
    rw [norm_mul]
    have hb : ‖jetDirectionalMultiplier α u q‖ ≤ |R| * ‖u‖ :=
      (jetDirectionalMultiplier_norm_le α u q).trans
        (mul_le_mul_of_nonneg_right (hq.trans (le_abs_self R)) (norm_nonneg u))
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- The differentiated spectral density defines a low function on the same carrier. -/
@[expose] noncomputable def JetLowFunction.directional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (u : ℂ) : JetLowFunction R α where
  spectralMeasure := φ.spectralMeasure
  finite := φ.finite
  density q := jetDirectionalMultiplier α u q * φ.density q
  density_integrable := φ.directional_integrable u
  support := φ.support

/-- Differentiation of the low function along a real line is exactly
multiplication of its spectral density. -/
theorem JetLowFunction.hasDerivAt_directional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (x u : ℂ) :
    HasDerivAt (fun t : ℝ => φ.value (x + t • u)) (φ.directional u |>.value x) 0 := by
  let c : ℝ := -jetLabelSign α / (2 * Real.pi)
  let L := innerSL ℝ (E := ℂ)
  have hm : Integrable (fun q : ℂ => ‖q‖ * ‖φ.density q‖) φ.spectralMeasure := by
    simpa using φ.moment_integrable 1
  have hf := VectorFourier.hasFDerivAt_fourierIntegral L φ.density_integrable hm (c • x)
  have hg : HasDerivAt (fun t : ℝ => c • (x + t • u)) (c • u) 0 := by
    convert! (((hasDerivAt_const (0 : ℝ) x).add
      ((hasDerivAt_id (0 : ℝ)).smul_const u)).const_smul c) using 1 <;>
      simp only [Pi.smul_apply, Pi.add_apply, smul_add, zero_add, one_smul, id_eq]
  have hf0 : HasFDerivAt
      (VectorFourier.fourierIntegral Real.fourierChar φ.spectralMeasure L.toLinearMap₁₂ φ.density)
      (VectorFourier.fourierIntegral Real.fourierChar φ.spectralMeasure L.toLinearMap₁₂
        (VectorFourier.fourierSMulRight L φ.density) (c • x))
      (c • (x + (0 : ℝ) • u)) := by
    simpa only [zero_smul, add_zero] using hf
  have hh := hf0.comp_hasDerivAt 0 hg
  have he : (VectorFourier.fourierIntegral Real.fourierChar φ.spectralMeasure
      L.toLinearMap₁₂ (VectorFourier.fourierSMulRight L φ.density) (c • x)) (c • u) =
        (φ.directional u).value x := by
    have hint : Integrable (VectorFourier.fourierSMulRight L φ.density) φ.spectralMeasure :=
      (hm.const_mul (2 * Real.pi * ‖L‖)).mono'
        φ.density_integrable.aestronglyMeasurable.fourierSMulRight
        (Filter.Eventually.of_forall fun q => by
          simpa only [mul_assoc] using VectorFourier.norm_fourierSMulRight_le L φ.density q)
    rw [VectorFourier.fourierIntegral_continuousLinearMap_apply Real.continuous_fourierChar hint]
    unfold JetLowFunction.value VectorFourier.fourierIntegral
    apply integral_congr_ae
    filter_upwards with q
    change (Real.fourierChar (-inner ℝ q (c • x)) : ℂ) •
      (-(2 * Real.pi * Complex.I) • (inner ℝ q (c • u)) • φ.density q) =
      (Real.fourierChar (-inner ℝ q (c • x)) : ℂ) •
        (jetDirectionalMultiplier α u q * φ.density q)
    congr 1
    rw [real_inner_smul_right]
    simp only [jetDirectionalMultiplier, Complex.real_smul, smul_eq_mul]
    dsimp [c]
    push_cast
    field_simp
    <;> ring
  rw [he] at hh
  convert! hh using 1

/-- The sampling identity for the actual directional derivative, including a plane-wave spectrum. -/
theorem JetLowFunction.sampling_directional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (D : InfraredShellData) (h : ℕ)
    (hR : R ≤ 2 * infraredScale D h) (hchart : R ≤ Real.pi) (x u : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        ((x.re, x.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.directional u).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ))
      ((φ.directional u).value x) :=
  (φ.directional u).sampling D h hR hchart x

/-- Successive directional derivatives, kept as spectral low functions.
Coordinate words with at most two entries realize all jet labels. -/
@[expose] noncomputable def JetLowFunction.iteratedDirectional {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) : List ℂ → JetLowFunction R α
  | [] => φ
  | u :: us => (φ.directional u).iteratedDirectional us

/-- The sampling identity after any finite sequence of actual directional derivatives.
No enlargement of the spectral support is needed. -/
theorem JetLowFunction.sampling_iterated {R : ℝ} {α : Fin 4}
    (φ : JetLowFunction R α) (directions : List ℂ) (D : InfraredShellData) (h : ℕ)
    (hR : R ≤ 2 * infraredScale D h) (hchart : R ≤ Real.pi) (x : ℂ) :
    HasSum (fun y : Fin 2 → ℤ =>
      shellInverseFourierInterpolation (renormalizedExternalCutoff D h)
        ((x.re, x.im) - ((y 0 : ℝ), (y 1 : ℝ))) *
        (φ.iteratedDirectional directions).value (⟨(y 0 : ℝ), (y 1 : ℝ)⟩ : ℂ))
      ((φ.iteratedDirectional directions).value x) :=
  (φ.iteratedDirectional directions).sampling D h hR hchart x

end TiltedIsing.Impl.RG
