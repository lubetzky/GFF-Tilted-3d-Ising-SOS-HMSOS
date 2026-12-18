-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointUniqueness
public import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # Parameter independence of planar endpoint coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Endpoint witnesses obtained with different nonnegative decay parameters and
geometric rates agree. Both estimates are reduced to the smaller weight and
larger rate before applying uniqueness. -/
theorem referencePlanar_endpointCoefficient_unique_of_parameters {r q f : ℕ}
    (κ₁ κ₂ : ℝ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (A B θ₁ θ₂ : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hθ₁ : θ₁ < 1) (hθ₂ : θ₂ < 1)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hμ : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ₁ x ∂
      (μ - referencePlanar_coefficient (r := r) χ α 0 N j).variation) ≤ A * θ₁^N)
    (hν : ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ₂ x ∂
      (ν - referencePlanar_coefficient (r := r) χ α 0 N j).variation) ≤ B * θ₂^N) :
    μ = ν := by
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  apply referencePlanar_endpointCoefficient_unique (min κ₁ κ₂) (le_min hκ₁ hκ₂)
    A B (max θ₁ θ₂) hA hB (max_lt hθ₁ hθ₂) χ α j μ ν
  · intro N
    exact (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ₁ (min κ₁ κ₂) (min_le_left _ _) x).trans
      ((hμ N).trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) N)))
  · intro N
    exact (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ₂ (min κ₁ κ₂) (min_le_right _ _) x).trans
      ((hν N).trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) N)))

end TiltedIsing.Impl.RG
