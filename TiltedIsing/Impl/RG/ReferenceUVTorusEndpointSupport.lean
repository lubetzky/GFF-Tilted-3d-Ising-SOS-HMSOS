-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Pinned support of the matching-scale coefficient limits -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- Weighted variation convergence preserves any common almost-everywhere
support condition. This does not require the measures to have densities. -/
theorem referenceUV_ae_of_weightedVariationCutoff
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ) (W : ℕ → VectorMeasure X ℂ)
    (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (hΔ : ∀ N, (∫⁻ x, w x ∂(μ-W N).variation) ≤ A*θ^N)
    (p : X → Prop) (hp : ∀ N, ∀ᵐ x ∂(W N).variation, p x) :
    ∀ᵐ x ∂μ.variation, p x := by
  rw [ae_iff]
  have h (N : ℕ) : μ.variation {x | ¬p x} ≤ A*θ^N := by
    have hdom : μ.variation ≤ (μ-W N).variation+(W N).variation := by
      simpa only [sub_add_cancel] using (VectorMeasure.variation_add_le (μ := μ-W N) (ν := W N))
    have hnull := ae_iff.mp (hp N)
    calc
      _ ≤ ((μ-W N).variation+(W N).variation) {x | ¬p x} := Measure.le_iff'.mp hdom _
      _ = (μ-W N).variation {x | ¬p x} := by rw [Measure.add_apply, hnull, add_zero]
      _ ≤ (μ-W N).variation Set.univ := measure_mono (Set.subset_univ _)
      _ ≤ ∫⁻ x, w x ∂(μ-W N).variation := by rw [← lintegral_one]; exact lintegral_mono hw
      _ ≤ _ := hΔ N
  have ht : Tendsto (fun N : ℕ => A*θ^N) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hA)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds ht h) bot_le

/-- The weighted cutoff limit retains its original root and may still
charge arbitrary collision diagonals through that root. -/
theorem referenceUV_torusEndpointLimit_anchor_eq_zero_ae
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (κ : ℝ) (hκ : 0 ≤ κ) (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hΔ : ∀ N : ℕ, (∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(μ-referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j).variation) ≤ A*θ^N) :
    ∀ᵐ x ∂μ.variation, x j = 0 := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  exact referenceUV_ae_of_weightedVariationCutoff μ
    (fun N => referenceUV_torusCoefficient (r := r) L hL v χ α N 0 N j)
    (referenceUV_torusSteinerWeight L κ) (referenceUV_torusSteinerWeight_one_le L κ hκ)
    A θ hA hθ hΔ (fun x => x j = 0)
    (fun N => referenceUV_torusCoefficient_anchor_eq_zero_ae L hL v hv χ α N 0 N j)

end TiltedIsing.Impl.RG
