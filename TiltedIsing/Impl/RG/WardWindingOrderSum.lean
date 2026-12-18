-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusConnectedSeries
import all TiltedIsing.Impl.RG.WardTwoRootSeriesBudget
import Mathlib.Tactic

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

/-- The linear count of possible defect locations is summable at the
ordinary activity threshold. The volume tail can be included in the
common prefactor without changing the activity threshold. -/
theorem wardWinding_orderSum_le_of_tupleMass
    {I H : Type*} (e : I → ℝ≥0∞) (b : H → ℝ≥0∞) (θ C W : ℝ≥0∞)
    (hSmall : θ * (∑' i, e i) ≤ 1/2)
    (mass : (n : ℕ) → H → (Fin (n+1) → I) → ℝ≥0∞)
    (hMass : ∀ n h p, mass n h p ≤
      W * (2*(n+1 : ℝ≥0∞)+C) * θ^(n+1) * b h * ∏ i, e (p i)) :
    (∑' n : ℕ, ∑' h, ∑' p, mass n h p) ≤
      4 * W * (2+C) * θ * (∑' i, e i) * (∑' h, b h) := by
  let E := ∑' i, e i
  let B := ∑' h, b h
  let A (n : ℕ) := (n+1 : ℝ≥0∞) * (θ*E)^n
  let K := W*(2+C)*θ*E*B
  have hOrder (n : ℕ) : (∑' h, ∑' p, mass n h p) ≤ A n*K := by
    have hLinear : 2*(n+1 : ℝ≥0∞)+C ≤ (2+C)*(n+1) := by
      rw [add_mul]
      exact add_le_add le_rfl (le_mul_of_one_le_right' (by simp))
    calc
      _ ≤ ∑' h, ∑' p : Fin (n+1) → I,
          W*((2+C)*(n+1))*θ^(n+1)*b h*∏ i, e (p i) :=
        ENNReal.tsum_le_tsum fun h => ENNReal.tsum_le_tsum fun p =>
          (hMass n h p).trans (mul_le_mul' (mul_le_mul' (mul_le_mul'
            (mul_le_mul' le_rfl hLinear) le_rfl) le_rfl) le_rfl)
      _ = ∑' h, (A n*(W*(2+C)*θ*E))*b h := by
        apply tsum_congr
        intro h
        rw [ENNReal.tsum_mul_left, tsum_pi_product, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
        simp only [A, E, mul_pow, pow_succ]
        ac_rfl
      _ = _ := by rw [ENNReal.tsum_mul_left]; dsimp only [K, B]; ac_rfl
  calc
    _ ≤ ∑' n, A n*K := ENNReal.tsum_le_tsum hOrder
    _ = (∑' n, A n)*K := ENNReal.tsum_mul_right
    _ ≤ 4*K := mul_le_mul' (wardTwoRoot_geometricWeight_sum_le (θ*E) hSmall) le_rfl
    _ = _ := by dsimp only [K, E, B]; ac_rfl

end TiltedIsing.Impl.RG.Weak51.WardMerger
