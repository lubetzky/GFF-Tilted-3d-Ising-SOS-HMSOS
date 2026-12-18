-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointMarkBound
import Mathlib.Tactic

/-! # Monotonicity of the planar endpoint weight -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Reducing the decay parameter reduces the planar Steiner weight. -/
theorem referencePlanar_steinerWeight_mono_parameter {I : Type*} [Fintype I] [Nonempty I]
    (κ κ' : ℝ) (h : κ' ≤ κ) (x : I → ℝ × ℝ) :
    referencePlanar_steinerWeight κ' x ≤ referencePlanar_steinerWeight κ x := by
  classical
  unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ referenceUV_steinerLength (Finset.univ.image x) :=
    referenceUV_steinerLength_nonneg _ (Finset.univ_nonempty.image x)
  gcongr

/-- The weighted degree sum decreases with the decay parameter. -/
theorem referencePlanar_degreeSum_mono_parameter
    (κ κ' : ℝ) (h : κ' ≤ κ) (a : ℝ≥0∞)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (∑' f, a^(f+1) * ∑ α : Fin (f+1) → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν (f+1) α).variation) ≤
    ∑' f, a^(f+1) * ∑ α : Fin (f+1) → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν (f+1) α).variation := by
  apply ENNReal.tsum_le_tsum
  intro f
  apply mul_le_mul' le_rfl
  apply Finset.sum_le_sum
  intro α hα
  exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ κ' h x

/-- If the vacuum sector vanishes, the full degree sum is monotone too. -/
theorem referencePlanar_degreeSum_mono_parameter_of_vacuum_zero
    (κ κ' : ℝ) (h : κ' ≤ κ) (a : ℝ≥0∞)
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hzero : ∀ α, ν 0 α = 0) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ' x ∂(ν f α).variation) ≤
    ∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation := by
  apply ENNReal.tsum_le_tsum
  intro f
  cases f with
  | zero => simp [hzero, VectorMeasure.variation_zero]
  | succ f =>
    apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro α hα
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ κ' h x

end TiltedIsing.Impl.RG
