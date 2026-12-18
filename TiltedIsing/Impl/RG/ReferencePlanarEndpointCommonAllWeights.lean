-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointFamilyUniqueness
public import TiltedIsing.Impl.RG.ReferencePlanarTheoremOneReserves
import Mathlib.Tactic

/-! # Coupling independence of the planar endpoint coefficients -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The fixed-reserve construction can use a single family of orderwise
coefficients for every coupling: every family selected by the half-disc
construction agrees with it in the retained degrees. -/
theorem referencePlanar_fixedReserve_commonCoefficients_allWeights :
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
        (∀ (f : ℕ), 2 ≤ f → Even f → ∀ α r, μ f α r = ν f α r) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • ν f α r).variation Set.univ) ≠ ⊤,
        ∀ κ' : ℝ, κ' ≤ κ → ∀ a : ℝ≥0∞, a ≤ ENNReal.ofReal (2 * ρ) →
        ReferencePlanarTheoremOne
          (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α))
          κ' a
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))) := by
  obtain ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, H⟩ := referencePlanar_theoremOne_fixedReserve_allWeights
  obtain ⟨μ, hμ, _, _⟩ := H 0 (by simp)
  refine ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, hμ, ?_⟩
  intro g hg
  obtain ⟨ν, hν, hs, hOne⟩ := H g hg
  refine ⟨ν, ?_, hs, hOne⟩
  let A : ℕ → ℕ → ℝ≥0∞ := fun f r =>
    (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
      ((ENNReal.ofReal γ)⁻¹)^(r+1))) * (1 - 3 / 4 : ℝ≥0∞)⁻¹
  have hA : ∀ f r, A f r ≠ ⊤ := by
    intro f r
    have hγ0 : ENNReal.ofReal γ ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hγ)
    have ht : (3 / 4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hi : (1 - 3 / 4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by
      simp [ne_of_gt (tsub_pos_iff_lt.mpr ht)]
    unfold A
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (by finiteness) (ENNReal.pow_ne_top (by simpa using hγ0)))) hi
  have ht : (3 / 4 : ℝ≥0∞) < 1 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div]
  apply referencePlanar_endpointFamily_unique_of_parameters κ κ hκ.le hκ.le A A
    (3 / 4) (3 / 4) hA hA ht ht μ ν
  · intro f hf α r N
    have h := hμ f hf α r N
    dsimp only at h
    have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
        Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
    rw [hj] at h
    change _ ≤ (_ * _) * _
    rw [mul_right_comm]
    exact h
  · intro f hf α r N
    have h := hν f hf α r N
    dsimp only at h
    have hj : (finSumFinEquiv.symm (⟨0, by omega⟩ : Fin (f + 0)) : Fin f ⊕ Fin 0) =
        Sum.inl ⟨0, by omega⟩ := finSumFinEquiv_symm_apply_castAdd ⟨0, by omega⟩
    rw [hj] at h
    change _ ≤ (_ * _) * _
    rw [mul_right_comm]
    exact h

end TiltedIsing.Impl.RG
