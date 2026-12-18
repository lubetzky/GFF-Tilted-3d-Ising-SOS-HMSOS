-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4FirstSuccessorNeutral
public import TiltedIsing.Impl.Reference.W4OrdinaryBulkCap
public import TiltedIsing.Impl.Reference.PlaneSlotConstSelected
import Mathlib.Tactic

/-! # Chart-uniform constants of the physical depth-one base

The consumer `Packet7W1SelectedPhysical` fixes its coupling radius and quartic guard before the
chart index.  This file supplies the chart-uniform inputs for making the per-chart constants of the
first successor and of the shell-zero caps uniform over the charts of one member (the uniform
statements themselves are in `W4UniformFirstShell`): the coupling disc of the first kinetic
ratio comes from the compact family of Gaussian widths of the selected charts and the discriminant
floor `s ^ 2`, the scale `infraredScale _ 0` of every selected chart is `s / 2`, and the position
map has operator norm at most `4 support`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- The first scale of every selected chart of the member is `s / 2`. -/
theorem packet7W4_selectedChart_infraredScale_zero
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    infraredScale (packet7C3SelectedChart P i).shell 0 = s.val / 2 := by
  have hs := congrArg (fun a => a.val / 2) (P.chart i.1 i.2).1
  change (packet7C3SelectedChart P i).shell.dStar.val = s.val / 2 at hs
  unfold infraredScale
  rw [hs]
  ring

/-- The discriminant of every selected chart is at least `s ^ 2`. -/
theorem packet7W4_selectedChart_discriminant_ge
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    s.val ^ 2 ≤ (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant := by
  rw [← (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc_sq]
  exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2

/-- The scaled physical position map is bounded by twice the norm of the chart matrix. -/
theorem packet7W4_scaledPhysicalPosition_le_twice_chartNorm (G : AdaptedInfraredCutoffData) :
    ‖(packet7C3ScaledPhysicalPosition G).toContinuousLinearMap‖ ≤
      2 * ‖G.A.toContinuousLinearMap‖ := by
  have hvec (x : ℝ × ℝ) (hx : ‖x‖ ≤ 1) : ‖G.A x‖ ≤ ‖G.A.toContinuousLinearMap‖ := by
    calc
      ‖G.A x‖ ≤ ‖G.A.toContinuousLinearMap‖ * ‖x‖ := G.A.toContinuousLinearMap.le_opNorm x
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) hx
  have h₀ := hvec (1,0) (by simp [Prod.norm_def])
  have h₁ := hvec (0,1) (by simp [Prod.norm_def])
  have hcoord₀₀ := (norm_fst_le (G.A (1,0))).trans h₀
  have hcoord₁₀ := (norm_snd_le (G.A (1,0))).trans h₀
  have hcoord₀₁ := (norm_fst_le (G.A (0,1))).trans h₁
  have hcoord₁₁ := (norm_snd_le (G.A (0,1))).trans h₁
  refine (packet7C3ScaledPhysicalPosition_norm_le G).trans ?_
  simp only [packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
    referenceLatticeOrientedMatrix, referenceLatticeOriented]
  split_ifs <;> simp only [referenceLatticeAdaptedMatrix, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    referenceLatticeFlavorExchange_A_apply, referenceLatticeReflection_apply, abs_neg]
  all_goals
    apply max_le
    · simpa only [two_mul, Real.norm_eq_abs] using add_le_add hcoord₁₀ hcoord₀₀
    · simpa only [two_mul, Real.norm_eq_abs] using add_le_add hcoord₁₁ hcoord₀₁

/-- The scaled physical position map of every selected chart of the member has operator norm at
most `4 support`, with no smallness of the member. -/
theorem packet7W4_selectedChart_position_norm_le
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    ‖(packet7C3ScaledPhysicalPosition (packet7C3SelectedChart P i)).toContinuousLinearMap‖ ≤
      4 * support := by
  refine (packet7W4_scaledPhysicalPosition_le_twice_chartNorm _).trans ?_
  have h := (packet7C3SelectedChart_A_norm_le P i).2
  linarith only [h]

/-- **Uniform first kinetic ratio.**  One coupling radius makes the first selected kinetic ratio
at most `1 / 96` on every selected chart of the member.  The radius comes from the compact family
of Gaussian widths of the selected charts and the discriminant floor `s ^ 2`. -/
theorem packet7W4_selectedInitialRatio_uniform
    (P : VacuumPacketOneMember W support s b) :
    ∃ r : ℝ, 0 < r ∧ ∀ i : W.weights × DressedSourceParameter s.val b,
      ∀ g ∈ Metric.ball (0 : ℂ) r,
        ‖packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0‖ ≤ 1 / 96 := by
  classical
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  have hd : 0 < s.val ^ 2 := pow_pos s.property 2
  obtain ⟨R, B, hR, hB, H⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_compact K isCompact_Icc
    hpos (s.val ^ 2) hd
  refine ⟨min R (1 / (96 * (B + 1))), lt_min hR (by positivity), fun i g hg => ?_⟩
  have hgR : g ∈ Metric.ball (0 : ℂ) R :=
    Metric.ball_subset_ball (min_le_left _ _) hg
  have hgB : ‖g‖ ≤ 1 / (96 * (B + 1)) :=
    (mem_ball_zero_iff.mp hg).le.trans (min_le_right _ _)
  obtain ⟨J, _, _, hJ⟩ := H (packet7C3SelectedChart P i)
    (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i)
  obtain ⟨_, hlin, _⟩ := hJ g hgR
  have hratio : packet7C3SelectedNativeRatios (packet7C3SelectedChart P i) g 0 =
      (packet7C3Parameters (packet7C3SelectedChart P i)).scalarRatio
        (limitLocalValues (packet7InitialRadius (packet7C3SelectedChart P i))
          (gmt20NativeUVRestart (packet7C3Parameters (packet7C3SelectedChart P i))
            packet7C3UVProfile (packet7InitialRadius (packet7C3SelectedChart P i))
            packet7Gaussian g)) := by
    dsimp [packet7C3SelectedNativeRatios]
    rw [gmt20NativePotential]
  rw [hratio]
  refine hlin.trans ?_
  calc B * ‖g‖ ≤ B * (1 / (96 * (B + 1))) := mul_le_mul_of_nonneg_left hgB hB
    _ ≤ 1 / 96 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith

end TiltedIsing.Impl.Reference.Packet7R1
