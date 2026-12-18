-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardOccupiedMass
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingSeries
import TiltedIsing.Impl.RG.SharpTwoEdgeWardScaleZeroFieldBound

/-! # Linear readout bounds for occupied C.3 vertices -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Every fixed-period readout of an occupied restored vertex is
dominated by its pinned variation. The constant is chosen before
the incoming coupling order and the pinned measure. -/
theorem packet7C3WardOccupiedVertex_readout_norm_le
    (c L T : ℝ) [Fact (0 < T)] (hT : 0 < T) (a : ℂ)
    {f : ℕ} (β : Fin f → Bool × Bool) (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ (K : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure K.variation],
        let V := ∑ u : Finset (Fin (4*irDim c L)),
          (∫ᵛ x, (basis _).coord u (ExteriorAlgebra.ιMulti ℂ f
            (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))))
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T K]) • basis _ u
        ‖l V‖ ≤ B * K.variation.real Set.univ := by
  classical
  let m := irDim c L
  let I := Finset (Fin (4*m))
  let F (u : I) (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) := (basis m).coord u
    (ExteriorAlgebra.ιMulti ℂ f
      (fun k => packet7C3RetainedPositionProbe c L T a (β k) (x (.inl k))))
  have hBound (u : I) : ∃ A : ℝ, ∀ x, ‖F u x‖ ≤ A :=
    (wardOccupiedProbe_coord_measurable_bounded c L T a β u).2
  choose A hA using hBound
  let B := ∑ u : I, (max 0 (A u) * T^2) * ‖l (basis m u)‖
  refine ⟨B, Finset.sum_nonneg fun u _ => by positivity, ?_⟩
  intro K _ V
  let C (u : I) := ∫ᵛ x, F u x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T K]
  have hRead : l V = ∑ u : I, C u * l (basis m u) := by
    simp only [V, C, F, m, I, map_sum, map_smul, smul_eq_mul]
  rw [hRead]
  calc
    _ ≤ ∑ u : I, ‖C u * l (basis m u)‖ := norm_sum_le _ _
    _ ≤ ∑ u : I, ((max 0 (A u) * T^2) * ‖l (basis m u)‖) * K.variation.real Set.univ := by
      refine Finset.sum_le_sum fun u _ => ?_
      have hu := restoredPair_norm_le T hT K (F u) (max 0 (A u)) (le_max_left _ _)
        (fun x => (hA u x).trans (le_max_right _ _))
      rw [norm_mul, mul_right_comm _ ‖l (basis m u)‖]
      exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]

end TiltedIsing.Impl.Reference
