-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointSupport
import Mathlib.Tactic

/-! # Uniqueness of the planar ultraviolet endpoint -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- Two weighted variation limits of the same cutoff family coincide. This
identifies endpoint coefficients independently of the constants used to
construct them. -/
theorem referencePlanar_weightedCutoffLimit_unique
    {X : Type*} [MeasurableSpace X] (μ ν : VectorMeasure X ℂ)
    (W : ℕ → VectorMeasure X ℂ) (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A B θ : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hθ : θ < 1)
    (hμ : ∀ N, (∫⁻ x, w x ∂(μ - W N).variation) ≤ A * θ^N)
    (hν : ∀ N, (∫⁻ x, w x ∂(ν - W N).variation) ≤ B * θ^N) : μ = ν := by
  have h (N : ℕ) : (μ - ν).variation Set.univ ≤ (A + B) * θ^N := by
    have hdom : (μ - ν).variation ≤ (μ - W N).variation + (ν - W N).variation := by
      have H := VectorMeasure.variation_add_le (μ := μ - W N) (ν := -(ν - W N))
      have heq : μ - W N + -(ν - W N) = μ - ν := by abel
      simpa only [VectorMeasure.variation_neg, heq] using H
    calc
      _ ≤ ((μ - W N).variation + (ν - W N).variation) Set.univ := hdom _
      _ = (μ - W N).variation Set.univ + (ν - W N).variation Set.univ := Measure.add_apply _ _ _
      _ ≤ (∫⁻ x, w x ∂(μ - W N).variation) + (∫⁻ x, w x ∂(ν - W N).variation) := by
        gcongr <;> rw [← lintegral_one] <;> exact lintegral_mono hw
      _ ≤ A * θ^N + B * θ^N := add_le_add (hμ N) (hν N)
      _ = _ := by rw [add_mul]
  have ht : Tendsto (fun N : ℕ => (A+B)*θ^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr (ENNReal.add_ne_top.mpr ⟨hA,hB⟩))
  have hz : (μ - ν).variation Set.univ = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht h) bot_le
  have hv : (μ - ν).variation = 0 := Measure.measure_univ_eq_zero.mp hz
  exact sub_eq_zero.mp (VectorMeasure.variation_eq_zero.mp hv)

/-- The positive-degree planar endpoint coefficient is independent of the
witness selected by the cutoff construction. -/
theorem referencePlanar_endpointCoefficient_unique {r q f : ℕ}
    (κ : ℝ) (hκ : 0 ≤ κ) (A B θ : ℝ≥0∞)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hθ : θ < 1)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hμ : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (μ - referencePlanar_coefficient (r := r) χ α 0 N j).variation) ≤ A * θ^N)
    (hν : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂
      (ν - referencePlanar_coefficient (r := r) χ α 0 N j).variation) ≤ B * θ^N) :
    μ = ν := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referencePlanar_weightedCutoffLimit_unique μ ν _ _
    (referencePlanar_steinerWeight_one_le κ hκ) A B θ hA hB hθ hμ hν

end TiltedIsing.Impl.RG
