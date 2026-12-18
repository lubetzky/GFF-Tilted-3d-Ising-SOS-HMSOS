-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
import Mathlib.Tactic

/-! # Size data for the finite-degree local symbol tests -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The ray used to test a Taylor polynomial can have a fixed endpoint
outside the shrinking shell. Summability at a positive radius extends
to each larger radius by a bound at the fixed exterior degree. -/
theorem PlaneLabelSizeData.of_radius_of_derivativeCap
    (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
    (dirs : ∀ l, Fin (deg l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (deg l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    {r R : ℝ} (hr : 0 < r) (hR : 0 ≤ R)
    (hsize : PlaneLabelSizeData D deg dirs U r)
    (hdirs : ∀ l k, (dirs l k).length ≤ 2) :
    PlaneLabelSizeData D deg dirs U R := by
  classical
  refine ⟨hsize.1, fun n => ?_⟩
  let C := max 1 (R/r)
  have hC : 1 ≤ C := le_max_left ..
  have hRr : R ≤ C * r := (div_le_iff₀ hr).mp (le_max_right 1 _)
  refine ((hsize.2 n).mul_left (C^(2*n))).of_nonneg_of_le ?_ ?_
  · intro l
    split_ifs
    · exact mul_nonneg (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hR) _)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · intro l
    by_cases h : deg l = n
    · simp only [h, ite_true]
      let k := ∑ x, (dirs l x).length
      have hk : k ≤ 2*n := by
        calc
          k ≤ ∑ _ : Fin (deg l), 2 := Finset.sum_le_sum fun i _ => hdirs l i
          _ = 2*n := by simp [h, Nat.mul_comm]
      have hh : (planeSlotConst D * R)^k ≤ C^(2*n) * (planeSlotConst D * r)^k := by
        calc
          _ ≤ (C * (planeSlotConst D * r))^k := by
            apply pow_le_pow_left₀ (mul_nonneg (planeSlotConst_nonneg D) hR)
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hRr (planeSlotConst_nonneg D)
          _ ≤ _ := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hk)
              (pow_nonneg (mul_nonneg (planeSlotConst_nonneg D) hr.le) _)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh ENNReal.toReal_nonneg
    · simp [h]

end TiltedIsing.Impl.Reference.Packet7R1
