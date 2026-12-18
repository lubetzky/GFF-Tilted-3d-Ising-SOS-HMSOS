-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledTorusDomination
import TiltedIsing.Impl.Reference.LabelledDerivativeLineRate
import all TiltedIsing.Impl.Reference.PlaneRatioLineMass
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Finite-period covariance stability under a moving incoming ratio -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open Filter Metric GMT20Parameters
open scoped Topology

/-- Changing the incoming ratio in a differentiated torus covariance preserves
the centered-cell decay, with one factor of the ratio difference. -/
theorem selectedOrdinary_torusCoordinate_sub_le_of_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        ∀ (j : ℕ) (z z' : ℂ), ‖z‖ ≤ 1 / 4 → ‖z'‖ ≤ 1 / 4 →
        ∀ (w : ℤˣ) (a b : ℕ), a + b ≤ 4 →
        let r := ((2 : ℝ)^j)⁻¹
        ∀ {L : ℝ}, 1 ≤ r * L → ∀ x : ℝ × ℝ, |x.1| ≤ L / 2 → |x.2| ≤ L / 2 →
          ‖absorbedTorusShellCoordinate Q c L j z w a b x -
            absorbedTorusShellCoordinate Q c L j z' w a b x‖ ≤
            B * r^(1+(a+b)) * Real.exp (-δ * √(r * ‖x‖)) * ‖z-z'‖ := by
  obtain ⟨M, δ, hM, hδ, hLine⟩ := selectedOrdinary_torusCoordinate_domination P
  refine ⟨8 * M, 3 * δ / 4, by positivity, by positivity, ?_⟩
  intro i D Q c j z z' hz hz' w a b hab r L hL x h₁ h₂
  let F (u : ℂ) := absorbedTorusShellCoordinate Q c L j u w a b x
  let N := M * r^(1+(a+b)) * Real.exp (-(3*δ/4) * √(r * ‖x‖))
  have hDiff := absorbedTorusShellCoordinate_differentiableOn_ratio Q c L j w a b x
  have hDeriv (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) (1/4)) : ‖deriv F u‖ ≤ N/(1/8) := by
    have hSub : closedBall u (1/8) ⊆ ball (0 : ℂ) (1/2) := by
      intro y hy
      exact mem_ball.mpr ((dist_triangle y u 0).trans_lt
        (by linarith only [mem_closedBall.mp hy, mem_closedBall.mp hu]))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num)
      (hDiff.diffContOnCl_ball hSub) (fun y hy =>
        (hLine i j y (mem_ball_zero_iff.mp (hSub (sphere_subset_closedBall hy))).le
          w a b hab).2 hL x h₁ h₂)
  have hAt (u : ℂ) (hu : u ∈ closedBall (0 : ℂ) (1/4)) : DifferentiableAt ℂ F u :=
    hDiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr
      ((mem_closedBall_zero_iff.mp hu).trans_lt (by norm_num))))
  refine ((convex_closedBall (0 : ℂ) (1/4)).norm_image_sub_le_of_norm_deriv_le hAt hDeriv
    (mem_closedBall_zero_iff.mpr hz') (mem_closedBall_zero_iff.mpr hz)).trans_eq ?_
  dsimp only [N]
  ring

/-- The finite-period covariance at a converging incoming ratio has the same
plane limit as the covariance at the limiting ratio. -/
theorem selectedOrdinary_torusCoordinate_tendsto_of_moving_ratio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b)
    (j : ℕ) (z : ℝ → ℂ) (z₀ : ℂ)
    (hz : Tendsto z atTop (𝓝 z₀)) (hz₀ : ‖z₀‖ < 1 / 4)
    (w : ℤˣ) (a b : ℕ) (hab : a + b ≤ 4) (x : ℝ × ℝ) :
    let D := packet7C3SelectedChart P i
    let Q := packet7C3Parameters D
    let c := packet7InitialRadius D
    Tendsto (fun L : ℝ => absorbedTorusShellCoordinate Q c L j (z L) w a b x) atTop
      (𝓝 (shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z₀ w))
        (a,b) x)) := by
  intro D Q c
  obtain ⟨B, δ, _, _, hBound⟩ := selectedOrdinary_torusCoordinate_sub_le_of_ratio P
  let r : ℝ := ((2 : ℝ)^j)⁻¹
  let K := B * r^(1+(a+b)) * Real.exp (-δ * √(r * ‖x‖))
  have hAt : Tendsto (fun L : ℝ => r * L) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (show 0 < r by dsimp [r]; positivity)).2 tendsto_id
  have hDiff : Tendsto (fun L : ℝ =>
    absorbedTorusShellCoordinate Q c L j (z L) w a b x -
      absorbedTorusShellCoordinate Q c L j z₀ w a b x) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    refine squeeze_zero' (g := fun L => K * ‖z L - z₀‖)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hz.norm.eventually_lt_const hz₀, hAt.eventually_ge_atTop 1,
        eventually_ge_atTop (2 * |x.1|), eventually_ge_atTop (2 * |x.2|)]
          with L hratio hL h₁ h₂
      exact hBound i j (z L) z₀ hratio.le hz₀.le w a b hab hL x
        (by linarith) (by linarith)
    · simpa only [sub_self, norm_zero, mul_zero] using
        ((hz.sub (tendsto_const_nhds (x := z₀))).norm.const_mul K)
  have hFixed := absorbedTorusShellCoordinate_tendsto_plane_ratio Q
    (packet7InitialRadius_pos D) a b j z₀ (hz₀.le.trans (by norm_num)) w x
  change Tendsto (fun L : ℝ => absorbedTorusShellCoordinate Q c L j z₀ w a b x) atTop
    (𝓝 (shellMultiPartial (shellInverseFourierInterpolation (Q.shellMultiplier c j z₀ w))
      (a,b) x)) at hFixed
  simpa only [sub_add_cancel, zero_add] using hDiff.add hFixed

end TiltedIsing.Impl.Reference.Packet7R1
