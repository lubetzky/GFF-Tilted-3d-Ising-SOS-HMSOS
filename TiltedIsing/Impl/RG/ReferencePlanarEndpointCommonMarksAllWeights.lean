-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonSummability
public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonAllWeights

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- One coupling-independent family has summable retained series on the
fixed half-disc, and its marks agree with a planar weighted-bound witness. -/
theorem referencePlanar_fixedReserve_commonMarks_allWeights :
    ∃ κ γ ρ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < γ ∧ 0 < ρ ∧ B ≠ ⊤ ∧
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
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
      ∃ ν : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∃ hs : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤,
      ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
        referencePlanar_endpointMarks
          (fun f α => referenceUV_sumCoefficients
            (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)) =
        referencePlanar_endpointMarks
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α)) ∧
        ∀ κ' : ℝ, κ' ≤ κ → ∀ a : ℝ≥0∞, a ≤ ENNReal.ofReal (2 * ρ) →
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α))
          κ' a
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  obtain ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, hμ, H⟩ :=
    referencePlanar_fixedReserve_commonCoefficients_allWeights
  refine ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, hμ, ?_⟩
  intro g hg
  obtain ⟨ν, heq, hs, hOne⟩ := H g hg
  obtain ⟨ht, hmarks⟩ := referencePlanar_retainedMarks_series_eq_of_witness μ ν g hs heq
  exact ⟨ν, hs, ht, hmarks, hOne⟩

end TiltedIsing.Impl.RG
