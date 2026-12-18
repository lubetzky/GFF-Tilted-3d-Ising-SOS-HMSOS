-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import Mathlib.Tactic

/-! # The positive-field Steiner mass of the selected shell-zero input -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Flatten the actual ordinary and subtracted kinetic words while retaining
the Steiner weight on every coefficient variation. -/
theorem nativeCenteredZeroMeasure_steinerMass_le (T κ : ℝ) [Fact (0 < T)] (z γ : ℂ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ρ : ℝ) :
    let V := nativeCenteredZeroMeasure z γ U K
    let M (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
      ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
        ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U f hf β (r+1)).variation)
      else 0
    (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(V l).variation)) ≤
      (∑' f : ℕ, ENNReal.ofReal (ρ^f) * M f) +
        ENNReal.ofReal (ρ^2) * (‖(1+z)⁻¹‖ₑ * ∑ w, (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K w).variation)) := by
  classical
  intro V M
  let A (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
    (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(V l).variation)
  rw [show (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
    (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(V l).variation)) = ∑' l, A l from rfl, ENNReal.summable.tsum_sum ENNReal.summable]
  apply add_le_add
  · rw [ENNReal.tsum_sigma']
    let F := {f : ℕ // 2 ≤ f ∧ Even f}
    refine le_trans ?_ (ENNReal.tsum_comp_le_tsum_of_injective
      (f := (Subtype.val : F → ℕ)) Subtype.val_injective
      (fun f : ℕ => ENNReal.ofReal (ρ^f) * M f))
    apply ENNReal.tsum_le_tsum
    intro f
    rw [ENNReal.tsum_prod']
    have hw (r : ℕ) (β : Fin f.val → Bool × Bool) :
        A (.inl ⟨f,(r,β)⟩) = ENNReal.ofReal (ρ^f.val) *
          (‖(1+z)⁻¹ ^ (f.val/2) * γ^(r+1)‖ₑ * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(U f.val f.property.1 β (r+1)).variation)) := by
      change ENNReal.ofReal (ρ^f.val) *
        (∫⁻ x, referenceUV_torusSteinerWeight T κ x
          ∂((((1+z)⁻¹ ^ (f.val/2) * γ^(r+1)) • U f.val f.property.1 β (r+1)).variation)) = _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure]
      rfl
    simp_rw [hw, tsum_fintype, ← Finset.mul_sum, ENNReal.tsum_mul_left]
    simp only [M, dite_eq_left f.property.1, le_refl]
  · have hw (w : ℤˣ) : A (.inr w) = ENNReal.ofReal (ρ^2) *
        (‖(1+z)⁻¹‖ₑ * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(K w).variation)) := by
      change ENNReal.ofReal (ρ^2) * (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(((-(1+z)⁻¹) • K w).variation)) = _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, nnnorm_neg]
      rfl
    rw [tsum_fintype]
    simp_rw [hw, ← Finset.mul_sum]
    exact le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
