-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # Planar endpoint bounds at reduced decay -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The evaluated planar endpoint keeps its support and geometric degree bound
when the positive Steiner decay parameter is reduced. -/
theorem referencePlanar_endpoint_evaluate_reducedWeight (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (g : ℂ) (a : ℝ≥0∞), ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
        4 * a * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_coefficient (r := r + 1)
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)
        (∀ α, ν 0 α = 0) ∧
        (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
          ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) ∧
        ∀ κ' : ℝ, κ' ≤ κ →
        (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν f α).variation) ≤
          (B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
            (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
            (1 - 4 * a * ENNReal.ofReal ε)⁻¹ := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_endpoint_evaluate_markSupport ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro g a hg ha
  obtain ⟨μ, hΔ, hs, hz, hp, hb⟩ := H g a hg ha
  refine ⟨μ, hΔ, hs, hz, hp, ?_⟩
  intro κ' hκ'
  exact (referencePlanar_degreeSum_mono_parameter_of_vacuum_zero κ κ' hκ' a _ hz).trans hb

end TiltedIsing.Impl.RG
