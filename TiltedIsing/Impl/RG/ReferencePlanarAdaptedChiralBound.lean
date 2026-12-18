-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedF57
import Mathlib.Tactic

/-! # Retained chiral factors

The finite-band transport leaves one inverse chiral factor per retained black
leg. A finite maximum bounds every such factor, including at degree zero.
-/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The actual retained-leg factor is bounded by an exponential in the
number of retained fields. -/
theorem referencePlanar_adapted_chiralFactor_bound
    (J g : ℂ) (c : Bool → ℂ) (f : ℕ) (α : Fin f → Bool × Bool) :
    ‖J * g * (c false * c true) *
      (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹‖ₑ ≤
      ‖J * g * (c false * c true)‖ₑ *
        (max 1 (max ‖(c false)⁻¹‖ₑ ‖(c true)⁻¹‖ₑ))^f := by
  rw [enorm_mul, ← Finset.prod_inv_distrib]
  apply mul_le_mul' le_rfl
  calc
    ‖∏ i, (if (α i).2 then c (α i).1 else 1)⁻¹‖ₑ =
        ∏ i, ‖(if (α i).2 then c (α i).1 else 1)⁻¹‖ₑ := by
          simp only [enorm_eq_nnnorm, nnnorm_prod]
          push_cast
          rfl

    _ ≤ ∏ _i : Fin f, max 1 (max ‖(c false)⁻¹‖ₑ ‖(c true)⁻¹‖ₑ) := by
      apply Finset.prod_le_prod'
      intro i hi
      cases h : (α i).2 <;> cases h' : (α i).1 <;>
        simp only [h, h', Bool.false_eq_true, ↓reduceIte, inv_one, enorm_one]
      · exact le_max_left _ _
      · exact le_max_left _ _
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · exact le_trans (le_max_right _ _) (le_max_right _ _)
    _ = _ := by simp

/-- The width-family variation reserve bounds the transported family with
its actual Jacobian, coupling and retained chiral factors. -/
theorem referencePlanar_adapted_chiralWeighted_bound_of_frame
    [JetSamplingKernel] (κ : ℝ) (a B : ℝ≥0∞) (J g : ℂ) (c : Bool → ℂ)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hB : (∑' f, (a * max 1 (max ‖(c false)⁻¹‖ₑ ‖(c true)⁻¹‖ₑ))^f *
      ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ B) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂
        ((J * g * (c false * c true) *
          (∏ i, if (α i).2 then c (α i).1 else 1)⁻¹) • ν f α).variation) ≤
      ‖J * g * (c false * c true)‖ₑ * B := by
  exact referencePlanar_adapted_weightedDegree_bound_of_frame κ a _ _ B ν _
    (fun f α => referencePlanar_adapted_chiralFactor_bound J g c f α) hB

end TiltedIsing.Impl.RG
