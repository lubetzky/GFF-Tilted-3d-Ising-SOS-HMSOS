-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio
public import TiltedIsing.Impl.Transfer.LastModeMovingF54ShellReserve
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeGrowth

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51 Transfer

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The outgoing divisor in the prepared torus step is the divisor in
the matched planar connected series. -/
theorem nativeState_divisor_eq_prescription (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) (j : ℕ) :
    PhysicalT2BulkHistory.divisor (movingNativeChart T.outer) T.compensated j =
      T.prescription.normalization j := by
  change 1 + KernelChart.z
    (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated (j + 1)).1 = _
  rw [T.nativeState_ratio_eq hM (j + 1),
    T.prescription_normalization_eq j]

/-- The common matched divisor supplies the planar and boosted torus
degree reserves when the matched scalar ratio is in the small interval. -/
theorem nativeState_degreeReserves_of_smallRatio (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) (C : JetFlowConstants) {cg : ℝ} (hcg : cg ≤ C.cΓ)
    (j : ℕ) (hz : |T.normalization.z (j + 1)| ≤ 1 / 192) :
    let ζ := PhysicalT2BulkHistory.divisor (movingNativeChart T.outer) T.compensated j
    ζ ≠ 0 ∧ ‖ζ - 1‖ ≤ 1 / 192 ∧
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 ∧
      (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) +
        4 * ((5 / 4 : ℝ) * (Real.sqrt cg / C.ρ)) ≤ 1 := by
  intro ζ
  have hNear : ‖ζ - 1‖ ≤ 1 / 192 := by
    change ‖PhysicalT2BulkHistory.divisor (movingNativeChart T.outer) T.compensated j - 1‖ ≤ _
    rw [T.nativeState_divisor_eq_prescription hM j, T.prescription_normalization_eq j,
      add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact hz
  have hne : ζ ≠ 0 := by
    intro hzero
    rw [hzero, zero_sub, norm_neg, norm_one] at hNear
    norm_num at hNear
  obtain ⟨hbase, hboost⟩ := lastMode_sampledShell_degreeReserve_of_f54 C hcg ζ hNear
  exact ⟨hne, hNear, hbase, hboost⟩

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
