-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Tactic

/-! # Uniform operator estimates from an outer address envelope -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric Set

private theorem item4_fderiv_norm_le_of_value_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : E → F) {R r m : ℝ} (hr : r < R)
    (hf : DifferentiableOn ℂ f (ball 0 R))
    (hm : ∀ x ∈ ball (0 : E) R, ‖f x‖ ≤ m) {x : E} (hx : x ∈ ball 0 r) :
    ‖fderiv ℂ f x‖ ≤ 2 * m / (R - r) := by
  have hxR : x ∈ ball (0 : E) R := ball_subset_ball hr.le hx
  have hin : ball x (R - r) ⊆ ball (0 : E) R := by
    apply ball_subset_ball'
    linarith [mem_ball.mp hx]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball (hf.mono hin) _ (sub_pos.mpr hr)
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  linarith [norm_sub_le (f y) (f x), hm y (hin hy), hm x hxR]

/-- An outer envelope of canonical values and trims gives a single
envelope of values and derivative operator norms on the inner ball.
The estimate applies to the full endpoint-space operator norm. -/
theorem Item4Lift.ordinaryEnvelope_of_outer
    {D : KernelChart} {Qin Qout : JetKernelTreeNormParameters} {J : ℕ}
    (L : Item4Lift D Qin Qout J) {R r : ℝ} (hr : r < R)
    (hDiff : ∀ i, DifferentiableOn ℂ (L.value i) (ball 0 R) ∧
      DifferentiableOn ℂ (L.trim i) (ball 0 R))
    (w : Item4RootIx J → ℝ) (hw : Summable w)
    (hValue : ∀ x ∈ ball 0 R, ∀ i, ‖L.value i x‖ + ‖L.trim i x‖ ≤ w i) :
    ∃ e : Item4RootIx J → ℝ, Summable e ∧
      ∀ x ∈ ball 0 r, ∀ i,
        ‖L.value i x‖ + ‖L.trim i x‖ +
          ‖fderiv ℂ (L.value i) x‖ + ‖fderiv ℂ (L.trim i) x‖ ≤ e i := by
  refine ⟨fun i => (1 + 4 / (R - r)) * w i, hw.mul_left _, ?_⟩
  intro x hx i
  have h₁ := item4_fderiv_norm_le_of_value_bound (L.value i) hr (hDiff i).1
    (fun y hy => (le_add_of_nonneg_right (norm_nonneg (L.trim i y))).trans (hValue y hy i)) hx
  have h₂ := item4_fderiv_norm_le_of_value_bound (L.trim i) hr (hDiff i).2
    (fun y hy => (le_add_of_nonneg_left (norm_nonneg (L.value i y))).trans (hValue y hy i)) hx
  have h := hValue x (ball_subset_ball hr.le hx) i
  calc
    _ ≤ w i + 2 * w i / (R - r) + 2 * w i / (R - r) := add_le_add (add_le_add h h₁) h₂
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
