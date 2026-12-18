-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarSingleBlockBudget
import TiltedIsing.Impl.RG.ReferenceUVTorusSelfShellNorm
import Mathlib.Tactic

/-! # Norm of the single-block contracted contribution -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- At least one contracted pair pays a quadratic Gram reserve in the
single-block norm. The remaining input mass is multiplied by the
full incoming fermion fugacity. -/
theorem referencePlanar_p115_weightedSingleBlockBudget_le_of_colorBound
    {d : ℕ} (f : ℕ) (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (a Γ A : ℝ) (ha : 0 ≤ a) (hA : 0 < A) (hreserve : a/A + Real.sqrt Γ/A ≤ 4/5)
    (W : ℝ≥0∞)
    (H : (u : Finset (Fin (2*d))) → (Fin u.card → Bool × Bool) → ℝ≥0∞)
    (hcolor : ∀ u, (∑ α, H u α) ≤
      W * ((f.choose u.card : ℝ≥0∞) *
        (if 2 ≤ f-u.card then ENNReal.ofReal ((Real.sqrt Γ)^(f-u.card)) else 0))) :
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * ∑ α, H u α) ≤
      ENNReal.ofReal (25 * (Real.sqrt Γ/A)^2) * (ENNReal.ofReal (A^f) * W) := by
  classical
  let X (t : ℕ) := if 2 ≤ f-t then (f.choose t : ℝ) * (Real.sqrt Γ)^(f-t) else 0
  have hX (t : ℕ) : ENNReal.ofReal (X t) =
      (f.choose t : ℝ≥0∞) * (if 2 ≤ f-t then ENNReal.ofReal ((Real.sqrt Γ)^(f-t)) else 0) := by
    by_cases ht : 2 ≤ f-t
    · simp only [X, ite_eq_left ht, ENNReal.ofReal_mul (show 0 ≤ (f.choose t : ℝ) by positivity),
        ENNReal.ofReal_natCast]
    · simp [X, ht]
  have hbound := referenceUV_singleInputDegreeWeight_le f (U.image Finset.card)
    a (Real.sqrt Γ) A ha (Real.sqrt_nonneg _) hA hreserve
  calc
    _ ≤ ∑ u ∈ U, ENNReal.ofReal (a^u.card) * (W * ENNReal.ofReal (X u.card)) := by
      refine Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl ?_
      rw [hX]
      exact hcolor u
    _ = W * ENNReal.ofReal (∑ t ∈ U.image Finset.card, a^t * X t) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (pow_nonneg ha _) (by
        dsimp [X]
        split_ifs <;> positivity)),
        Finset.sum_image hU, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [ENNReal.ofReal_mul (pow_nonneg ha _)]
      ac_rfl
    _ ≤ W * ENNReal.ofReal ((25 * (Real.sqrt Γ/A)^2) * A^f) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hbound)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      ac_rfl

end TiltedIsing.Impl.RG
