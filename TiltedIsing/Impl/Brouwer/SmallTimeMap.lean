-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The small-time flow map of a vector field vanishing on the sphere

The first half of the project's proof of Brouwer's fixed-point theorem, which follows
the volume argument of J. Milnor (Amer. Math. Monthly 85 (1978), 521--524) as simplified by
C. A. Rogers (Amer. Math. Monthly 87 (1980), 525--527).

Let `B` be the closed unit ball of a real normed space `V`, let `G : V → V` be differentiable within
`B` with derivative `G' x` bounded by `C` on `B`, and let `G` vanish on the unit sphere.  For
`0 ≤ t` with `t * C < 1` the map `x ↦ x + t • G x` is injective on `B` (mean value inequality), and
maps onto `B` provided it maps `B` into `B` (contraction principle applied to the extension of `G`
by zero outside `B`, which is `C`-Lipschitz because every segment from `B` to the complement of `B`
meets the sphere).
-/

@[expose] public section

namespace TiltedIsing.Impl.Brouwer

open Metric Set

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A segment from a point of the closed unit ball to a point outside it meets the unit sphere. -/
theorem exists_norm_lineMap_eq_one {x y : V} (hx : ‖x‖ ≤ 1) (hy : 1 < ‖y‖) :
    ∃ s ∈ Icc (0 : ℝ) 1, ‖x + s • (y - x)‖ = 1 := by
  have hc : Continuous fun s : ℝ => ‖x + s • (y - x)‖ := by fun_prop
  have h1 : (1 : ℝ) ∈ Icc ‖x + (0 : ℝ) • (y - x)‖ ‖x + (1 : ℝ) • (y - x)‖ := by
    simp only [zero_smul, add_zero, one_smul, add_sub_cancel]
    exact ⟨hx, hy.le⟩
  obtain ⟨s, hs, hs1⟩ := intermediate_value_Icc zero_le_one hc.continuousOn h1
  exact ⟨s, hs, hs1⟩

variable {G : V → V} {G' : V → V →L[ℝ] V} {C : ℝ}

/-- Mean value inequality across the sphere: if `x` is in the closed unit ball and `y` is not,
then `‖G x‖ ≤ C * ‖x - y‖`, because `G` vanishes on the sphere point of the segment `[x, y]`. -/
theorem norm_le_mul_norm_sub_of_mem_of_notMem
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    {x y : V} (hx : x ∈ closedBall (0 : V) 1) (hy : y ∉ closedBall (0 : V) 1) :
    ‖G x‖ ≤ C * ‖x - y‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  obtain ⟨s, ⟨hs0, hs1⟩, hz⟩ := exists_norm_lineMap_eq_one (mem_closedBall_zero_iff.1 hx)
    (by simpa [mem_closedBall_zero_iff] using hy)
  have hzB : x + s • (y - x) ∈ closedBall (0 : V) 1 := mem_closedBall_zero_iff.2 hz.le
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hC (convex_closedBall 0 1)
    hzB hx
  rw [hG0 _ hz, sub_zero] at h
  have hxz : ‖x - (x + s • (y - x))‖ ≤ ‖x - y‖ := by
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev y x]
    exact mul_le_of_le_one_left (norm_nonneg _) hs1
  exact h.trans (mul_le_mul_of_nonneg_left hxz hC0)

/-- The extension of `G` by zero outside the closed unit ball is `C`-Lipschitz. -/
theorem norm_indicator_sub_le
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    (x y : V) :
    ‖(closedBall (0 : V) 1).indicator G x - (closedBall (0 : V) 1).indicator G y‖ ≤
      C * ‖x - y‖ := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  by_cases hx : x ∈ closedBall (0 : V) 1 <;> by_cases hy : y ∈ closedBall (0 : V) 1
  · rw [indicator_of_mem hx, indicator_of_mem hy]
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hC (convex_closedBall 0 1) hy hx
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero]
    exact norm_le_mul_norm_sub_of_mem_of_notMem hG hC hG0 hx hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg, norm_sub_rev]
    exact norm_le_mul_norm_sub_of_mem_of_notMem hG hC hG0 hy hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    exact mul_nonneg hC0 (norm_nonneg _)

/-- The small-time map `x ↦ x + t • G x` is injective on the closed unit ball when `t * C < 1`. -/
theorem injOn_add_smul
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1) :
    InjOn (fun x => x + t • G x) (closedBall (0 : V) 1) := by
  intro x hx y hy hxy
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hG hC (convex_closedBall 0 1)
    hy hx
  have hxy' : x - y = -(t • (G x - G y)) := by
    simp only [smul_sub, neg_sub]
    have : x + t • G x - (y + t • G y) = 0 := sub_eq_zero.2 hxy
    rw [← sub_eq_zero, ← this]
    abel
  have h2 : ‖x - y‖ ≤ t * (C * ‖x - y‖) := by
    calc ‖x - y‖ = t * ‖G x - G y‖ := by
          rw [hxy', norm_neg, norm_smul, Real.norm_of_nonneg ht0]
      _ ≤ t * (C * ‖x - y‖) := mul_le_mul_of_nonneg_left h ht0
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- The small-time map is onto the closed unit ball when `t * C < 1`, provided `V` is complete. -/
theorem exists_mem_closedBall_add_smul_eq [CompleteSpace V]
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1) {y : V} (hy : y ∈ closedBall (0 : V) 1) :
    ∃ x ∈ closedBall (0 : V) 1, x + t • G x = y := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self zero_le_one))
  have htC0 : 0 ≤ t * C := mul_nonneg ht0 hC0
  let T : V → V := fun x => y - t • (closedBall (0 : V) 1).indicator G x
  have hT : ContractingWith (t * C).toNNReal T := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ htC0]
      exact htC
    · rw [Real.coe_toNNReal _ htC0, dist_eq_norm, dist_eq_norm]
      have e : T a - T b = t • ((closedBall (0 : V) 1).indicator G b -
          (closedBall (0 : V) 1).indicator G a) := by
        simp only [T, smul_sub]; abel
      rw [e, norm_smul, Real.norm_of_nonneg ht0, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_indicator_sub_le hG hC hG0 b a |>.trans_eq (by rw [norm_sub_rev])) ht0
  have : Nonempty V := ⟨0⟩
  obtain ⟨xx, hx⟩ : ∃ xx, y - t • (closedBall (0 : V) 1).indicator G xx = xx :=
    ⟨_, ContractingWith.fixedPoint_isFixedPt hT⟩
  by_cases hxB : xx ∈ closedBall (0 : V) 1
  · refine ⟨xx, hxB, ?_⟩
    rw [indicator_of_mem hxB] at hx
    calc xx + t • G xx = (y - t • G xx) + t • G xx := by rw [hx]
      _ = y := sub_add_cancel _ _
  · exfalso
    apply hxB
    rw [indicator_of_notMem hxB, smul_zero, sub_zero] at hx
    rw [← hx]
    exact hy

/-- If `x ↦ x + t • G x` maps the closed unit ball into itself, then it maps it onto itself. -/
theorem image_add_smul_eq [CompleteSpace V]
    (hG : ∀ x ∈ closedBall (0 : V) 1, HasFDerivWithinAt G (G' x) (closedBall (0 : V) 1) x)
    (hC : ∀ x ∈ closedBall (0 : V) 1, ‖G' x‖ ≤ C) (hG0 : ∀ z : V, ‖z‖ = 1 → G z = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1)
    (hmaps : ∀ x ∈ closedBall (0 : V) 1, ‖x + t • G x‖ ≤ 1) :
    (fun x => x + t • G x) '' closedBall (0 : V) 1 = closedBall (0 : V) 1 := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.2 (hmaps x hx)
  · obtain ⟨x, hx, hxy⟩ := exists_mem_closedBall_add_smul_eq hG hC hG0 ht0 htC hy
    exact ⟨x, hx, hxy⟩

end TiltedIsing.Impl.Brouwer
