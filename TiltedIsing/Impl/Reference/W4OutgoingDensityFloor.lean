-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4CombinedSeedMassBound
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import Mathlib.Tactic

/-! # The outgoing-density floor is unconditional

On a disc of couplings uniform in the chart, the inverse of the initial outgoing density of the
one-source sector has norm at most `2`
(`selectedNativeUVRestart_initialColumn_guards`).  Hence its norm is at least `1/2`, which is
`Packet7W4OutgoingDensityFloor` with `δ = 1/2`, and the combined-seed plane-mass bound
`Packet7W4CombinedSeedPlaneMass` holds with no extra input. -/

@[expose] public section

open Metric

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}

/-- **The outgoing-density floor** with `δ = 1/2`, uniform in the chart. -/
theorem packet7W4_outgoingDensityFloor (P : VacuumPacketOneMember W support s b) :
    ∃ d₀ : ℝ, Packet7W4OutgoingDensityFloor P (1 / 2) d₀ := by
  obtain ⟨d, hd, H⟩ := selectedNativeUVRestart_initialColumn_guards P
  refine ⟨d / 2, by norm_num, half_pos hd, fun i g hg => ?_⟩
  obtain ⟨-, hne, hinv⟩ := H i 1 g (mem_ball_zero_iff.mpr (hg.trans_lt (half_lt_self hd)))
  have hpos : 0 < ‖packet7C3ComplexOutgoingDensity (packet7C3SelectedChart P i) g 0 1‖ :=
    norm_pos_iff.mpr hne
  rw [norm_inv] at hinv
  rw [inv_eq_one_div, div_le_iff₀ hpos] at hinv
  linarith

/-- **Plane-mass bounds of the combined plane seed, unconditionally** (clause
`W1SelectedPhysical.lean`).  For every degree weight `ρ ≥ 1` there are a coupling
threshold `κ₀`, a radius `d` and a constant `B₀`, before the chart, such that for `R ≤ d`,
`κ ≤ κ₀`, `B₀ ≤ B`, every chart and every ordinary plane seed the clause holds. -/
theorem packet7W4_combinedSeedPlaneMassProp (P : VacuumPacketOneMember W support s b)
    (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d B₀ : ℝ, 0 < κ₀ ∧ 0 < d ∧ 0 ≤ B₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (R ε κ B : ℝ), R ≤ d → κ ≤ κ₀ → B₀ ≤ B →
      ∀ seedP : {z : ℂ // z ∈ Metric.ball (0 : ℂ) R} →
        NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
        Packet7W4CombinedSeedPlaneMass P i R ε κ ρ B seedP := by
  obtain ⟨d₀, hfloor⟩ := packet7W4_outgoingDensityFloor P
  exact packet7W4_combinedSeedPlaneMassProp_of_densityFloor P ρ hρ hfloor

end TiltedIsing.Impl.Reference.Packet7R1
