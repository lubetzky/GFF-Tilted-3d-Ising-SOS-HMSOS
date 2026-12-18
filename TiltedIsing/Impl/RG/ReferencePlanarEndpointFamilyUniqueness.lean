-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointParameterUniqueness
import Mathlib.Tactic

/-! # Independence of the planar endpoint family -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Cutoff constructions with different weights and rates yield the same
coefficient family in every even degree used by the initial marks. -/
theorem referencePlanar_endpointFamily_unique_of_parameters
    (κ₁ κ₂ : ℝ) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (A B : ℕ → ℕ → ℝ≥0∞) (θ₁ θ₂ : ℝ≥0∞)
    (hA : ∀ f r, A f r ≠ ⊤) (hB : ∀ f r, B f r ≠ ⊤)
    (hθ₁ : θ₁ < 1) (hθ₂ : θ₂ < 1)
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      (∫⁻ x, referencePlanar_steinerWeight κ₁ x ∂
        (μ f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N (Sum.inl ⟨0, by omega⟩)).variation) ≤
        A f r * θ₁^N)
    (hν : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      (∫⁻ x, referencePlanar_steinerWeight κ₂ x ∂
        (ν f α r - referencePlanar_coefficient (r := r+1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N (Sum.inl ⟨0, by omega⟩)).variation) ≤
        B f r * θ₂^N) :
    ∀ (f : ℕ), 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r := by
  intro f hf he α r
  exact referencePlanar_endpointCoefficient_unique_of_parameters κ₁ κ₂ hκ₁ hκ₂
    (A f r) (B f r) θ₁ θ₂ (hA f r) (hB f r) hθ₁ hθ₂
    (Fin.elim0 : Fin 0 → Bool) α (Sum.inl ⟨0, by omega⟩)
    (μ f α r) (ν f α r) (hμ f ⟨hf, he⟩ α r) (hν f ⟨hf, he⟩ α r)

/-- The endpoint family is uniquely determined on the whole carrier when
both constructions use the zero convention outside the retained degrees. -/
theorem referencePlanar_endpointFamily_unique_of_zeroOutside
    (μ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hμ : ∀ f α r, ¬ (2 ≤ f ∧ Even f) → μ f α r = 0)
    (hν : ∀ f α r, ¬ (2 ≤ f ∧ Even f) → ν f α r = 0)
    (hvalid : ∀ (f : ℕ), 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r) :
    μ = ν := by
  funext f α r
  by_cases h : 2 ≤ f ∧ Even f
  · exact hvalid f h.1 h.2 α r
  · rw [hμ f α r h, hν f α r h]

end TiltedIsing.Impl.RG
