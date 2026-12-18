-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementLine
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import Mathlib.Tactic

/-! # Field masses and line moments at displaced child anchors -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

theorem norm_realPosition_sub (x y : Position) :
    ‖realPosition (x - y)‖ = dist (realPosition x) (realPosition y) := by
  rw [dist_eq_norm]
  congr 1
  ext <;> simp [realPosition, Int.cast_sub]

/-- A grouped line of (6.58), p. 58, pays any anchor-distance moment.
The two within-child support radii are charged at the same power. -/
theorem dressedFieldCovariance_anchor_bound_of_dressingDefined {j : ℕ} {z : ℝ}
    (hd : dressingDefined j z) (hz : 1 + z ≠ 0) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x y : Position) (F G : PlaneField) (r s : ℝ),
      0 ≤ r → 0 ≤ s →
      (∀ a ∈ F.support, dist (realPosition x) (realPosition a.1) ≤ r) →
      (∀ b ∈ G.support, dist (realPosition b.1) (realPosition y) ≤ s) →
      ‖planeFieldCovariance (dressedLine j z) F G‖ *
        (1 + dist (realPosition x) (realPosition y)) ^ m ≤
        fieldMass F * fieldMass G * (C * (1 + r) ^ m * (1 + s) ^ m) := by
  obtain ⟨C, hC, hline⟩ := dressedLine_power_bound_of_dressingDefined hd hz m
  refine ⟨C, hC, fun x y F G r s hr hs hF hG => ?_⟩
  let X := (1 + dist (realPosition x) (realPosition y)) ^ m
  let K := C * (1 + r) ^ m * (1 + s) ^ m
  have hX : 0 < X := by dsimp only [X]; positivity
  have hterm (a : Leg) (ha : a ∈ F.support) (b : Leg) (hb : b ∈ G.support) :
      ‖dressedLine j z a b‖ ≤ K / X := by
    have hd₁ := dist_triangle (realPosition x) (realPosition a.1) (realPosition y)
    have hd₂ := dist_triangle (realPosition a.1) (realPosition b.1) (realPosition y)
    let D := dist (realPosition a.1) (realPosition b.1)
    have hD : 0 ≤ D := dist_nonneg
    have hbnd : 1 + dist (realPosition x) (realPosition y) ≤ (1 + D) * (1 + r) * (1 + s) := by
      have htri : dist (realPosition x) (realPosition y) ≤ r + D + s := by
        dsimp only [D]
        linarith [hF a ha, hG b hb]
      calc
        _ ≤ 1 + D + r + s := by linarith
        _ ≤ (1 + D + r) * (1 + s) := by nlinarith [mul_nonneg (add_nonneg hD hr) hs]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hD hr]) (by positivity)
    apply (le_div_iff₀ hX).2
    calc
      _ ≤ ‖dressedLine j z a b‖ * ((1 + D) * (1 + r) * (1 + s)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbnd _) (norm_nonneg _)
      _ = (‖dressedLine j z a b‖ * (1 + D) ^ m) * (1 + r) ^ m * (1 + s) ^ m := by
        simp only [mul_pow]
        ring
      _ ≤ K := by
        have h := hline a b
        rw [norm_realPosition_sub] at h
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
          (by positivity)
  have h := norm_planeFieldCovariance_le (dressedLine j z) F G (K / X) hterm
  refine (mul_le_mul_of_nonneg_right h hX.le).trans_eq ?_
  rw [mul_assoc, div_mul_cancel₀ _ hX.ne']

end TiltedIsing.Impl.Reference.GMT17Printed
