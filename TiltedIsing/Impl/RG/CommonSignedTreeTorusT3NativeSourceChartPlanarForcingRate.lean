-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartScaledForcing

public section

namespace TiltedIsing.Impl.RG

/-- The residual, child-shift, and omitted-degree bounds have a common
positive rate after inserting the two shape factors (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem sourcedChart_planarForcing_le_of_geometry
    {H c rate L c₁ cg s N w : ℝ} (hH : 0 < H) (hc : 0 < c) (hRate : 0 < rate)
    (hw : 0 ≤ w) :
    let q := min (c * Real.sqrt ((4 * H)⁻¹ / (4 * Real.sqrt 2)))
      (min (c * Real.sqrt ((8 * H)⁻¹)) rate)
    let K := 6 * (max (250 * (L * c₁ / cg)) 2 + 2)
    0 < q ∧ 0 ≤ K ∧
      6 * (max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * N / (4 * Real.sqrt 2)))) +
        Real.exp (-(c * Real.sqrt (s * (N / (8 * H))))) +
        Real.exp (-rate * Real.sqrt (N * s))) * w ≤
        K * Real.exp (-q * Real.sqrt (N * s)) * w := by
  intro q K
  have hA : 0 < (4 * H)⁻¹ / (4 * Real.sqrt 2) := by positivity
  have hB : 0 < (8 * H)⁻¹ := by positivity
  have hM : 0 ≤ max (250 * (L * c₁ / cg)) 2 :=
    (by norm_num : (0 : ℝ) ≤ 2).trans (le_max_right _ _)
  have hq₁ : q ≤ c * Real.sqrt ((4 * H)⁻¹ / (4 * Real.sqrt 2)) := min_le_left _ _
  have hq₂ : q ≤ c * Real.sqrt ((8 * H)⁻¹) := (min_le_right _ _).trans (min_le_left _ _)
  have hq₃ : q ≤ rate := (min_le_right _ _).trans (min_le_right _ _)
  have hExp {r : ℝ} (hr : q ≤ r) :
      Real.exp (-r * Real.sqrt (N * s)) ≤ Real.exp (-q * Real.sqrt (N * s)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg _)
  have hEq₁ : s * ((4 * H)⁻¹ * N / (4 * Real.sqrt 2)) =
      ((4 * H)⁻¹ / (4 * Real.sqrt 2)) * (N * s) := by ring
  have hEq₂ : s * (N / (8 * H)) = (8 * H)⁻¹ * (N * s) := by
    rw [div_eq_mul_inv]
    ring
  have hExp₁ : Real.exp (-c * Real.sqrt (s * ((4 * H)⁻¹ * N / (4 * Real.sqrt 2)))) ≤
      Real.exp (-q * Real.sqrt (N * s)) := by
    rw [hEq₁, Real.sqrt_mul hA.le, ← mul_assoc]
    simpa only [neg_mul] using hExp hq₁
  have hExp₂ : Real.exp (-(c * Real.sqrt (s * (N / (8 * H))))) ≤
      Real.exp (-q * Real.sqrt (N * s)) := by
    rw [hEq₂, Real.sqrt_mul hB.le, ← mul_assoc]
    simpa only [neg_mul] using hExp hq₂
  refine ⟨lt_min (mul_pos hc (Real.sqrt_pos.2 hA))
    (lt_min (mul_pos hc (Real.sqrt_pos.2 hB)) hRate), by dsimp [K]; linarith only [hM], ?_⟩
  calc
    _ ≤ 6 * (max (250 * (L * c₁ / cg)) 2 *
        Real.exp (-q * Real.sqrt (N * s)) +
        Real.exp (-q * Real.sqrt (N * s)) +
        Real.exp (-q * Real.sqrt (N * s))) * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hExp₁ hM) hExp₂) (hExp hq₃))
        (by norm_num)) hw
    _ = _ := by dsimp [K]; ring

end TiltedIsing.Impl.RG
