-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContinuumBBF
import Mathlib.Tactic

/-! # Weighted reconstruction of rooted endpoint coefficients

The continuum coefficient may charge collision
diagonals. A single integral over the restored common translation
pays for the root. The uniform translated sampling sums pay for the
other fermion positions.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem complexVariation_prod_le
    {G X : Type*} [MeasurableSpace G] [MeasurableSpace X]
    (haar : Measure G) (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure haar] [IsFiniteMeasure μ.variation] :
    ((haar.withDensityᵥ fun _ => (1 : ℂ)).prod μ (ContinuousLinearMap.mul ℝ ℂ)).variation ≤
      haar.prod μ.variation := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let ν := haar.withDensityᵥ (fun _ => (1 : ℂ))
  have hv : ν.variation = haar := by
    rw [show ν = haar.withDensityᵥ (fun _ => (1 : ℂ)) from rfl,
      Measure.variation_withDensityᵥ (integrable_const 1)]
    simp
  have : IsFiniteMeasure ν.variation := hv ▸ inferInstance
  simpa only [B, ContinuousLinearMap.opENorm_mul, one_smul, hv] using
    (VectorMeasure.variation_prod_le (μ := ν) (ν := μ) (B := B))

/-- Rooted weighted sampling under the geometric gluing bound and
the uniform one-slot translated sampling bounds. Coefficients are
obtained by vector integration against the restored continuum measure. -/
theorem referenceUV_rootedEndpoint_sampling_bound_of_gluing
    {G X P : Type*} [MeasurableSpace G] [MeasurableSpace X] [Fintype P]
    (n : ℕ) (haar : Measure G) (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure haar] [IsFiniteMeasure μ.variation]
    (K : (Fin n → P) → G × X → ℂ) (w : X → ℝ≥0∞)
    (W : (Fin n → P) → ℝ≥0∞)
    (root : G → ℝ≥0∞) (b : Fin n → G × X → P → ℝ≥0∞) (C : Fin n → ℝ≥0∞)
    (hw : Measurable w) (hr : Measurable root)
    (hb : ∀ i p, Measurable (fun z => b i z p))
    (hglue : ∀ a z, W a * ‖K a z‖ₑ ≤ (root z.1 * w z.2) * ∏ i, b i z (a i))
    (hmass : ∀ i z, ∑ p : P, b i z p ≤ C i) :
    (∑ a : Fin n → P, W a *
      ‖∫ᵛ z, K a z ∂[ContinuousLinearMap.mul ℝ ℂ;
        (haar.withDensityᵥ fun _ => (1 : ℂ)).prod μ (ContinuousLinearMap.mul ℝ ℂ)]‖ₑ) ≤
      (∏ i, C i) * ((∫⁻ t, root t ∂haar) * ∫⁻ x, w x ∂μ.variation) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let σ := (haar.withDensityᵥ fun _ => (1 : ℂ)).prod μ B
  let M := haar.prod μ.variation
  let H := fun (a : Fin n → P) (z : G × X) => (root z.1 * w z.2) * ∏ i, b i z (a i)
  have hH (a : Fin n → P) : Measurable (H a) :=
    ((hr.comp measurable_fst).mul (hw.comp measurable_snd)).mul
      (Finset.measurable_prod _ (fun i _ => hb i (a i)))
  have hV : (σ.transpose B).variation = σ.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro a c; simp [B, nnnorm_mul])
  have hterm (a : Fin n → P) :
      W a * ‖∫ᵛ z, K a z ∂[B; σ]‖ₑ ≤ ∫⁻ z, H a z ∂M := by
    have hK : ‖∫ᵛ z, K a z ∂[B; σ]‖ₑ ≤ ∫⁻ z, ‖K a z‖ₑ ∂M := by
      refine VectorMeasure.enorm_integral_le_lintegral_enorm_transpose.trans ?_
      rw [hV]
      exact lintegral_mono' (complexVariation_prod_le haar μ) le_rfl
    refine (mul_le_mul_right hK _).trans ?_
    calc
      _ ≤ ∫⁻ z, W a * ‖K a z‖ₑ ∂M := lintegral_const_mul_le _ _
      _ ≤ _ := lintegral_mono (hglue a)
  change (∑ a, W a * ‖∫ᵛ z, K a z ∂[B; σ]‖ₑ) ≤ _
  calc
    _ ≤ ∑ a, ∫⁻ z, H a z ∂M := Finset.sum_le_sum (fun a _ => hterm a)
    _ = ∫⁻ z, ∑ a, H a z ∂M :=
      (lintegral_finsetSum _ (fun a _ => hH a)).symm
    _ ≤ ∫⁻ z, (∏ i, C i) * (root z.1 * w z.2) ∂M := by
      apply lintegral_mono
      intro z
      simp only [H, ← Finset.mul_sum, ← Fintype.prod_sum]
      rw [mul_comm (∏ i, C i)]
      exact mul_le_mul_right (Finset.prod_le_prod (fun i _ => hmass i z)) _
    _ = _ := by
      rw [lintegral_const_mul _ (by exact (hr.comp measurable_fst).mul (hw.comp measurable_snd))]
      rw [lintegral_prod_mul hr.aemeasurable hw.aemeasurable]

end TiltedIsing.Impl.RG
