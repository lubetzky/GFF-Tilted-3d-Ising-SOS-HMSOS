-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPeriodizedFixedReserve
import Mathlib.Tactic

/-! # Adjustable reserves for the planar endpoint

The fixed coupling disc admits every smaller Steiner decay and degree weight.
This is an intermediate step toward the uniform estimate.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The planar endpoint bound holds simultaneously at all smaller decay and
    degree weights, with the half-disc constants chosen before the coupling. -/
theorem referencePlanar_theoremOne_fixedReserve_allWeights :
    ∃ κ γ ρ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < γ ∧ 0 < ρ ∧ B ≠ ⊤ ∧
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_coefficient (r := r + 1)
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
              ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        ∀ κ' : ℝ, κ' ≤ κ → ∀ a : ℝ≥0∞, a ≤ ENNReal.ofReal (2 * ρ) →
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          κ' a
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  have hsqrt : Real.sqrt 1000 ≤ 32 := by
    apply Real.sqrt_le_iff.mpr
    norm_num
  obtain ⟨κ, ρ₀, γ, B, hκ, hρ₀, hγ, hB, H⟩ :=
    referencePlanar_endpoint_evaluate_reducedWeight (1 / 4096) (by norm_num) (by nlinarith)
  obtain ⟨ρ, hρ, ha⟩ := referencePlanar_degree_parameter_choice_half
    1 (1 / 4096) 1 (by norm_num) (by norm_num) (by norm_num)
  have ha' : 4 * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (1 / 4096 : ℝ) ≤ 1 / 2 := by
    simpa using ha
  refine ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, ?_⟩
  intro g hg
  obtain ⟨μ, hΔ, hs, hz, hp, hb⟩ := H g (ENNReal.ofReal (2 * ρ))
    (lt_of_le_of_lt hg (by norm_num)) (lt_of_le_of_lt ha' (by norm_num))
  refine ⟨μ, hΔ, hs, ?_⟩
  intro κ' hκ' a ha
  apply referencePlanar_theoremOne_mono_degree _ κ' a (ENNReal.ofReal (2 * ρ)) _ ha
  refine ⟨hp, (hb κ' hκ').trans ?_⟩
  have hfactor := referencePlanar_two_geometric_factors_le
    (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)
    (4 * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (1 / 4096 : ℝ)) hg ha'
  simpa only [mul_assoc] using mul_le_mul' le_rfl hfactor

end TiltedIsing.Impl.RG
