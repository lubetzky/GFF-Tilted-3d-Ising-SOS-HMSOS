-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTheoremOneInterface
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointHalfDisc
import Mathlib.Tactic

/-! # Planar weighted variation on a half-disc

A positive degree weight can be selected before the coupling. This is an
intermediate bound toward; matching this weight to the sampler and obtaining
the source's uniform constants remain separate steps.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The constructed planar endpoint satisfies the weighted-variation interface
with a positive degree weight and a linear coupling bound on a half-disc. -/
theorem referencePlanar_theoremOne_halfDisc (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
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
            (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
          κ (ENNReal.ofReal (2 * ρ))
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  obtain ⟨κ, ρ₀, γ, B, hκ, hρ₀, hγ, hB, H⟩ :=
    referencePlanar_theoremOne_of_endpoint ε hε hsmall
  obtain ⟨ρ, hρ, ha⟩ := referencePlanar_degree_parameter_choice_half
    1 ε 1 (by norm_num) hε.le (by norm_num)
  have ha' : 4 * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ε ≤ 1 / 2 := by
    simpa using ha
  refine ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, ?_⟩
  intro g hg
  obtain ⟨μ, hΔ, hs, hOne⟩ := H g (ENNReal.ofReal (2 * ρ))
    (lt_of_le_of_lt hg (by norm_num)) (lt_of_le_of_lt ha' (by norm_num))
  refine ⟨μ, hΔ, hs, ?_⟩
  obtain ⟨hp, hb⟩ := hOne κ le_rfl
  refine ⟨hp, hb.trans ?_⟩
  have hfactor := referencePlanar_two_geometric_factors_le
    (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)
    (4 * ENNReal.ofReal (2 * ρ) * ENNReal.ofReal ε) hg ha'
  simpa only [mul_assoc] using mul_le_mul' le_rfl hfactor

end TiltedIsing.Impl.RG
