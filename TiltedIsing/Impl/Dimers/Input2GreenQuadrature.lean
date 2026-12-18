-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureCutoffQuadrature

import Mathlib.Tactic

/-!
# Complex-valued quadrature on the tagged momentum grid

Stage E of the proof of the weighted bulk local statistics input needs the Riemann-sum error for
complex-valued Lipschitz integrands, uniformly in the offsets `τ₁, τ₂ ∈ [0, 1]`. The pressure limit
has the real-valued, logarithmic version `pressureCutoffLog_quadrature_error`; here its proof is
repeated for an arbitrary real Lipschitz function, and the complex case follows by splitting into
real and imaginary parts.
-/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Dimers

open RG

/-- Uniform tagged quadrature of a real Lipschitz function on the momentum square: the error of the
normalized `m × m` tagged grid sum against `(2π)⁻² ∫_□ f` is at most `4 π L / m`. -/
theorem taggedGrid_real_quadrature_error (f : ℝ × ℝ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ p q, |f p - f q| ≤ L * ‖p - q‖) (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        f (pressureTaggedGrid m τ₁ τ₂ i j)) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * ∫ k in momentumSquare, f k ∂(volume.prod volume)| ≤
      4 * Real.pi * L / m := by
  have hfc : Continuous f := by
    have : LipschitzWith ⟨L, hL⟩ f := LipschitzWith.of_dist_le_mul (fun p q => by
      rw [Real.dist_eq, dist_eq_norm]; exact hlip p q)
    exact this.continuous
  let g := f ∘ pressureUnitMomentum
  let L' := 2 * Real.pi * L
  have hg : Continuous g := hfc.comp (by fun_prop [pressureUnitMomentum])
  have hL' : 0 ≤ L' := by positivity
  have hlip' (u v : ℝ × ℝ) : |g u - g v| ≤ L' * ‖u - v‖ := by
    have h := hlip (pressureUnitMomentum u) (pressureUnitMomentum v)
    rw [pressureUnitMomentum_norm_sub] at h
    simpa only [g, Function.comp_apply, L', mul_assoc, mul_comm, mul_left_comm] using h
  have hq := uniformSquareQuadrature_lipschitz_error g hg L' hL' hlip' m hm τ₁ τ₂ hτ₁ hτ₂
  have havg : ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        f (pressureTaggedGrid m τ₁ τ₂ i j)) =
      (m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        g ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) := by
    simp_rw [← Finset.mul_sum]
    simp only [g, Function.comp_apply, pressureUnitMomentum, pressureTaggedGrid,
      pow_two, mul_inv]
    ring
  rw [havg]
  have hint := pressure_unitSquare_integral_eq_normalized f hfc
  change (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, g (u, v)) = _ at hint
  rw [← hint]
  apply hq.trans_eq
  dsimp [L']
  ring

/-- Uniform tagged quadrature of a complex Lipschitz function on the momentum square: the error is
at most `8 π L / m`. -/
theorem taggedGrid_complex_quadrature_error (G : ℝ × ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ p q, ‖G p - G q‖ ≤ L * ‖p - q‖) (m : ℕ) (hm : 0 < m) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(((m : ℝ) ^ 2)⁻¹ : ℝ) • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        G (pressureTaggedGrid m τ₁ τ₂ i j)) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • ∫ k in momentumSquare, G k ∂(volume.prod volume)‖ ≤
      8 * Real.pi * L / m := by
  have hGc : Continuous G := by
    have : LipschitzWith ⟨L, hL⟩ G := LipschitzWith.of_dist_le_mul (fun p q => by
      rw [dist_eq_norm, dist_eq_norm]; exact hlip p q)
    exact this.continuous
  have hsq : IsCompact momentumSquare := isCompact_Icc.prod isCompact_Icc
  have hint : IntegrableOn G momentumSquare (volume.prod volume) :=
    hGc.continuousOn.integrableOn_compact hsq
  have hre := taggedGrid_real_quadrature_error (fun p => (G p).re) L hL (fun p q => by
    have := hlip p q
    have h2 : |(G p).re - (G q).re| ≤ ‖G p - G q‖ := by
      simpa using Complex.abs_re_le_norm (G p - G q)
    exact h2.trans this) m hm τ₁ τ₂ hτ₁ hτ₂
  have him := taggedGrid_real_quadrature_error (fun p => (G p).im) L hL (fun p q => by
    have := hlip p q
    have h2 : |(G p).im - (G q).im| ≤ ‖G p - G q‖ := by
      simpa using Complex.abs_im_le_norm (G p - G q)
    exact h2.trans this) m hm τ₁ τ₂ hτ₁ hτ₂
  have hre' : (∫ k in momentumSquare, (G k).re ∂(volume.prod volume)) =
      (∫ k in momentumSquare, G k ∂(volume.prod volume)).re := by
    simpa using integral_re hint
  have him' : (∫ k in momentumSquare, (G k).im ∂(volume.prod volume)) =
      (∫ k in momentumSquare, G k ∂(volume.prod volume)).im := by
    simpa using integral_im hint
  rw [hre'] at hre
  rw [him'] at him
  set z := (((m : ℝ) ^ 2)⁻¹ : ℝ) • (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        G (pressureTaggedGrid m τ₁ τ₂ i j)) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) • ∫ k in momentumSquare, G k ∂(volume.prod volume) with hz
  have hzre : z.re = ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (G (pressureTaggedGrid m τ₁ τ₂ i j)).re) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * (∫ k in momentumSquare, G k ∂(volume.prod volume)).re := by
    simp only [hz, Complex.sub_re, Complex.smul_re, Complex.re_sum, smul_eq_mul]
  have hzim : z.im = ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        (G (pressureTaggedGrid m τ₁ τ₂ i j)).im) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) * (∫ k in momentumSquare, G k ∂(volume.prod volume)).im := by
    simp only [hz, Complex.sub_im, Complex.smul_im, Complex.im_sum, smul_eq_mul]
  have h1 := Complex.norm_le_abs_re_add_abs_im z
  rw [hzre, hzim] at h1
  calc ‖z‖ ≤ _ := h1
    _ ≤ 4 * Real.pi * L / m + 4 * Real.pi * L / m := add_le_add hre him
    _ = 8 * Real.pi * L / m := by ring

end TiltedIsing.Impl.Dimers

end
