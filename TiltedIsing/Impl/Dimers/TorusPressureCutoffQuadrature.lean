-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.TorusPressureGridEnvelope
import Mathlib.Tactic

/-! # Continuous clipped-log quadrature at an arbitrary threshold

The threshold can depend on the side length. This quantitative estimate is
uniform in both offsets, so it applies to any separated twist sequence.
-/

public section

open Classical MeasureTheory Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Dimers

open RG

/-- The logarithmic symbol clipped below at a positive threshold δ. -/
@[expose] noncomputable def pressureCutoffLog (w : LiquidHoneycombWeights)
    (δ : ℝ) (k : ℝ × ℝ) : ℝ := Real.log (max δ ‖kasteleynSymbol w k‖)

theorem continuous_pressureCutoffLog (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ) :
    Continuous (pressureCutoffLog w δ) := by
  apply Real.continuousOn_log.comp_continuous
  · exact continuous_const.max (by fun_prop [kasteleynSymbol])
  · intro k
    exact ne_of_gt (hδ.trans_le (le_max_left _ _))

theorem pressureCutoffLog_sub_le (w : LiquidHoneycombWeights) (δ : ℝ) (hδ : 0 < δ)
    (p q : ℝ × ℝ) :
    |pressureCutoffLog w δ p - pressureCutoffLog w δ q| ≤
      ((w.b + w.c) / δ) * ‖p - q‖ := by
  apply (abs_log_max_sub_log_max_le δ hδ ‖kasteleynSymbol w p‖ ‖kasteleynSymbol w q‖).trans
  have hn := (abs_norm_sub_norm_le (kasteleynSymbol w p) (kasteleynSymbol w q)).trans
    (kasteleynSymbol_norm_sub_le w p q)
  have hdiv := div_le_div_of_nonneg_right hn hδ.le
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hdiv

/-- Affine source momentum corresponding to unit-square coordinates. -/
@[expose] noncomputable def pressureUnitMomentum (u : ℝ × ℝ) : ℝ × ℝ :=
  (-Real.pi + 2 * Real.pi * u.1, -Real.pi + 2 * Real.pi * u.2)

theorem pressureUnitMomentum_norm_sub (u v : ℝ × ℝ) :
    ‖pressureUnitMomentum u - pressureUnitMomentum v‖ = 2 * Real.pi * ‖u - v‖ := by
  have he : pressureUnitMomentum u - pressureUnitMomentum v =
      (2 * Real.pi) • (u - v) := by
    ext <;> dsimp [pressureUnitMomentum] <;> ring
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 * Real.pi)]

/-- Quantitative normalized Riemann-sum error for the actual source
clipped symbol. All constants and the factor (2π)^(-2) are explicit. -/
theorem pressureCutoffLog_quadrature_error (w : LiquidHoneycombWeights)
    (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) (τ₁ τ₂ : ℝ)
    (hτ₁ : τ₁ ∈ Set.Icc (0 : ℝ) 1) (hτ₂ : τ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        pressureCutoffLog w δ (pressureTaggedGrid m τ₁ τ₂ i j)) -
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹) *
        ∫ k in momentumSquare, pressureCutoffLog w δ k ∂(volume.prod volume)| ≤
      (4 * Real.pi * (w.b + w.c)) / ((m : ℝ) * δ) := by
  let f := pressureCutoffLog w δ ∘ pressureUnitMomentum
  let L := 2 * Real.pi * ((w.b + w.c) / δ)
  have hf : Continuous f :=
    (continuous_pressureCutoffLog w δ hδ).comp (by fun_prop [pressureUnitMomentum])
  have hL : 0 ≤ L := by
    dsimp [L]
    exact mul_nonneg (by positivity) (div_nonneg (add_pos w.b_pos w.c_pos).le hδ.le)
  have hlip (u v : ℝ × ℝ) : |f u - f v| ≤ L * ‖u - v‖ := by
    have h := pressureCutoffLog_sub_le w δ hδ (pressureUnitMomentum u) (pressureUnitMomentum v)
    rw [pressureUnitMomentum_norm_sub] at h
    simpa only [f, Function.comp_apply, L, mul_assoc, mul_comm, mul_left_comm] using h
  have hq := uniformSquareQuadrature_lipschitz_error f hf L hL hlip m hm τ₁ τ₂ hτ₁ hτ₂
  have havg : ((m : ℝ) ^ 2)⁻¹ * (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        pressureCutoffLog w δ (pressureTaggedGrid m τ₁ τ₂ i j)) =
      (m : ℝ)⁻¹ * (∑ i ∈ Finset.range m, (m : ℝ)⁻¹ * ∑ j ∈ Finset.range m,
        f ((((i : ℝ) + τ₁) / m), (((j : ℝ) + τ₂) / m))) := by
    simp_rw [← Finset.mul_sum]
    simp only [f, Function.comp_apply, pressureUnitMomentum, pressureTaggedGrid,
      pow_two, mul_inv]
    ring
  rw [havg]
  have hint := pressure_unitSquare_integral_eq_normalized (pressureCutoffLog w δ)
    (continuous_pressureCutoffLog w δ hδ)
  change (∫ u in (0 : ℝ)..1, ∫ v in (0 : ℝ)..1, f (u, v)) = _ at hint
  rw [← hint]
  apply hq.trans_eq
  dsimp [L]
  ring

end TiltedIsing.Impl.Dimers
