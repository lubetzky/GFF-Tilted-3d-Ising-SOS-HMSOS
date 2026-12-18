-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4UniformChartBounds
public import TiltedIsing.Impl.Reference.JointStepGuards
public import TiltedIsing.Impl.Reference.C3QuarticIncrementRate
import TiltedIsing.Impl.Reference.C3QuarticRestartVolume
import Mathlib.Tactic

/-! # Linear bounds of the native quartic uniform in the chart

The clause `∀ k ≤ j, ‖quartic (k+1) / sqrtDisc ^ 2‖ ≤ Q * ‖g‖` of `Packet7W1SelectedPhysicalAtDepth`
asks, at the base `j = 0`, for a bound of the shell-one quartic that is linear in the coupling, with
`Q` and the coupling radius chosen before the chart.  The guard `‖quartic 1 g‖ ≤ ε` of `Prefix` does
not give it.  The shell-zero bound is unconditional (`packet7W4_zeroQuartic_linear_uniform`, from
`packet7C3ComplexQuartic_zeroStop_on_compact` on the compact family of Gaussian widths).  The
shell-one bound is derived from the half-rate increment export of R0
(`Packet7C3SelectedR0WithQuarticIncrementRateAtCap`) as a conditional helper. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Set Metric TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Shell-zero quartic, linear and uniform in the chart.**  One coupling radius and one constant,
both before the chart, bound the shell-zero quartic of every selected chart by a multiple of the
coupling. -/
theorem packet7W4_zeroQuartic_linear_uniform (P : VacuumPacketOneMember W support s b) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      ‖g‖ < r → ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g‖ ≤ A * ‖g‖ := by
  classical
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨R, A, hR, hA, H⟩ := packet7C3ComplexQuartic_zeroStop_on_compact K isCompact_Icc hpos
    (s.val ^ 2) (pow_pos s.property 2)
  refine ⟨R, A, hR, hA, fun i g hg => ?_⟩
  exact (H (packet7C3SelectedChart P i) (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
    (packet7W4_selectedChart_discriminant_ge P i)).2.2 g (mem_ball_zero_iff.mpr hg)

/-- **Shell-one quartic, linear and uniform in the chart, from R0.** Granted the half-rate
increment export `Packet7C3SelectedR0WithQuarticIncrementRateAtCap support S0` (which carries
the ordinary restart estimates and the GMT17 input as its own premises), for members with `s.val ≤ S`
there are a radius `r` and a constant `A`, both before the chart, with
`‖quartic 1 g‖ ≤ A * ‖g‖` for every chart and every `‖g‖ < r`. -/
theorem packet7W4_firstQuartic_linear_of_incrementRate (support S₀ : ℝ)
    (hR0 : Packet7C3SelectedR0WithQuarticIncrementRateAtCap support S₀) :
    ∃ S : ℝ, 0 < S ∧ ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
        ‖g‖ < r → ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ A * ‖g‖ := by
  obtain ⟨S, hS, -, H⟩ := hR0
  refine ⟨S, hS, fun W s b P hs => ?_⟩
  obtain ⟨R, hR, ⟨B, hB⟩, -⟩ := H W s b P hs
  obtain ⟨r₀, A₀, hr₀, hA₀, H₀⟩ := packet7W4_zeroQuartic_linear_uniform P
  refine ⟨min R r₀, |A₀| + |B|, lt_min hR hr₀, by positivity, fun i g hg => ?_⟩
  have h0 := H₀ i g (hg.trans_le (min_le_right _ _))
  have h1 := hB i 0 g (mem_ball_zero_iff.mpr (hg.trans_le (min_le_left _ _)))
  simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one, zero_add] at h1
  have h2 : ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤
      ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g‖ +
        ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g -
          packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g‖ := by
    have := norm_add_le (packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g)
      (packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g -
        packet7C3ComplexQuartic (packet7C3SelectedChart P i) 0 g)
    rwa [add_sub_cancel] at this
  have hn := norm_nonneg g
  nlinarith [le_abs_self A₀, le_abs_self B]

/-- The linear shell-one bound in the form of the clause of `Packet7W1SelectedPhysicalAtDepth`
at depth zero (the `k = 0` instance of `‖quartic (k+1) / sqrtDisc ^ 2‖ ≤ Q * ‖g‖`), from a linear
bound of the shell-one quartic. -/
theorem packet7W4_firstQuarticClause_of_linear (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) {A : ℝ} (hA : 0 ≤ A) {g : ℂ}
    (h : ‖packet7C3ComplexQuartic (packet7C3SelectedChart P i) 1 g‖ ≤ A * ‖g‖) :
    ∀ k ≤ 0, ‖((packet7C3NativeOrdinaryHistory (packet7C3SelectedChart P i) g).localCoefficients
        (k + 1)).quartic / ((packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc : ℂ) ^ 2‖ ≤
      A / s.val ^ 2 * ‖g‖ := by
  intro k hk
  obtain rfl := Nat.le_zero.mp hk
  exact selected_quartic_div_sqrtDisc_sq_le P i hA 1 h

end TiltedIsing.Impl.Reference.Packet7R1
