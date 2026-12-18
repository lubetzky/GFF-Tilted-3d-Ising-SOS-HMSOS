-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # Uniform sampling geometry on the selected compact-width charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.RG.Weak51

/-- The selected initial shell provides a common lower field radius
and a common upper bound for the inverse position map. -/
theorem routeB_selectedChart_samplingGeometry_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    let D := packet7C3SelectedChart P i
    s.val ≤ jetEnlargedSamplingRadius D 0 ∧
      ‖(nativeUVC3PositionEquiv (packet7C3Parameters D) (packet7InitialRadius D / 2)
        (packet7C3PositionScale_pos D)).symm.toContinuousLinearMap‖ ≤ max 1 (8 * support / s.val) := by
  intro D
  have hσ : infraredScale D.shell 0 = s.val / 2 := packet7W4_selectedChart_infraredScale_zero P i
  constructor
  · rw [jetEnlargedSamplingRadius, hσ, mul_div_cancel₀ _ two_ne_zero]
    exact le_mul_of_one_le_left s.property.le (le_max_left ..)
  · let E := (nativeUVC3PositionEquiv (packet7C3Parameters D) (packet7InitialRadius D / 2)
      (packet7C3PositionScale_pos D)).symm.toContinuousLinearMap
    have hE : (packet7C3ScaledPhysicalPosition D).toContinuousLinearMap =
        infraredScale D.shell 0 • E := by
      exact ContinuousLinearMap.ext fun _ => rfl
    have h := packet7W4_selectedChart_position_norm_le P i
    change ‖(packet7C3ScaledPhysicalPosition D).toContinuousLinearMap‖ ≤ _ at h
    rw [hE, norm_smul, hσ, Real.norm_of_nonneg (half_pos s.property).le] at h
    have h' : ‖E‖ ≤ 4 * support / (s.val / 2) :=
      (le_div_iff₀ (half_pos s.property)).mpr (by rwa [mul_comm ‖E‖])
    calc
      ‖E‖ ≤ 4 * support / (s.val / 2) := h'
      _ = 8 * support / s.val := by rw [div_div_eq_mul_div]; ring
      _ ≤ max 1 (8 * support / s.val) := le_max_right ..

end TiltedIsing.Impl.RG.Packet3
