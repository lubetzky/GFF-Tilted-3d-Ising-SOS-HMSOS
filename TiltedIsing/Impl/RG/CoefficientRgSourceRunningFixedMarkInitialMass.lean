-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkDegree
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialOutgoingMajorant
import Mathlib.Tactic

/-! # The initial fixed-mark majorant in inverse length units -/

public section

namespace TiltedIsing.Impl.RG

open scoped NNReal ENNReal

/-- The shell-zero budget from the marked first integration sums in
all complete field degrees and positive Taylor orders in the fixed-tuple
units. The radius can be chosen from a common initial marked norm.
No count of possible physical source positions enters this sum. -/
theorem sourceRGInitialFixedMarkMajorant_tsum
    {s ρ R : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (c : {x : ℝ // 0 < x}) (σ : NNReal) (hσ : 0 < σ) (B : ℝ≥0∞)
    (hDegree : 2 * ρ * Real.sqrt s / min 1 c.val < 1) (hRadius : R < σ) :
    let b := 2 * ρ * Real.sqrt s / min 1 c.val
    let t := R / (σ : ℝ)
    let A (d m : ℕ) :=
      s⁻¹ * ρ ^ (d + 2) * (Real.sqrt s) ^ (d + 2) *
        (sourceRGInitialMarkedChildBudget c σ B (d + 2) (m + 1) / ((d + 2).factorial : ℝ)) * R ^ (m + 1)
    Summable (fun u : ℕ × ℕ => A u.1 u.2) ∧
      (∑' d, ∑' m, A d m) =
        (4 * B.toReal / s) * (b ^ 2 / (1 - b)) * (t / (1 - t)) := by
  intro b t A
  have hσ' : (0 : ℝ) < σ := hσ
  have hc : 0 < min 1 c.val := lt_min one_pos c.property
  have hb₀ : 0 ≤ b := by
    unfold b
    exact div_nonneg (by positivity) hc.le
  have ht₀ : 0 ≤ t := div_nonneg hR hσ'.le
  have ht : t < 1 := (div_lt_one hσ').mpr hRadius
  let K := 4 * B.toReal / s
  have hEq (d m : ℕ) : A d m = (K * b ^ (d + 2)) * t ^ (m + 1) := by
    unfold A K b t
    rw [initialMarkedChildBudget_div_factorial c σ hσ B]
    simp only [mul_pow, div_eq_mul_inv]
    ring
  have hd := (summable_nat_add_iff 2).mpr (summable_geometric_of_lt_one hb₀ hDegree)
  have hm := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one ht₀ ht)
  have hK : 0 ≤ K := by unfold K; positivity
  have hb (d : ℕ) : 0 ≤ K * b ^ (d + 2) := by positivity
  have hD : (∑' d : ℕ, b ^ (d + 2)) = b ^ 2 / (1 - b) := by
    simp_rw [pow_add b]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hb₀ hDegree]
    ring
  have hM : (∑' m : ℕ, t ^ (m + 1)) = t / (1 - t) := by
    simp_rw [pow_succ t]
    rw [tsum_mul_right, tsum_geometric_of_lt_one ht₀ ht]
    ring
  have hInner (d : ℕ) : (∑' m, A d m) = K * b ^ (d + 2) * (t / (1 - t)) := by
    simp only [hEq, tsum_mul_left, hM]
  refine ⟨?_, ?_⟩
  · apply (summable_prod_of_nonneg (fun u : ℕ × ℕ => by
      rw [hEq]
      exact mul_nonneg (hb u.1) (pow_nonneg ht₀ _))).mpr
    constructor
    · intro d
      simp only [hEq]
      exact hm.mul_left _
    · simp only [hInner]
      exact (hd.mul_left K).mul_right _
  · simp only [hInner]
    rw [tsum_mul_right, tsum_mul_left, hD]

end TiltedIsing.Impl.RG

end
