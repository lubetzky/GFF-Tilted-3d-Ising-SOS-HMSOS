-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTorusChartAbsorb
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalDiameter
import Mathlib.Tactic

/-! # The chart weight on a torus of bounded shape, from the quotient diameter bound

The hypothesis `hdiam` of the chart-exponential estimates is discharged by the 
`uvPlaneTorusDiameterBound_two`: on a torus of shape norm at most `H` every tuple of the period
quotient has quotient diameter at most `2 H T.scale`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- On a torus of shape norm at most `H`, every receiving word has chart weight at most
`exp(κ sqrt(s (2 H N)))`, `N = T.scale`, for a scale `s ≤ 1`. -/
theorem uvChartWordWeight_le_exp_torus {κ s H : ℝ} (hκ : 0 ≤ κ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {T : RGTorusShape} (hT : rgTorusShapeNorm T ≤ H) {d : ℕ}
    (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)) :
    uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z ≤
      Real.exp (κ * Real.sqrt (s * (2 * H * (T.scale : ℝ)))) :=
  uvChartWordWeight_le_exp hκ hs0 hs1 (fun _ x => uvPlaneTorusDiameterBound_two H hT x) z

/-- The chart exponential of a torus of bounded shape is absorbed by half of the long decay
`exp(-a sqrt(s R))`, `R` a quarter of the systole, as soon as `κ sqrt(48 H²) ≤ a / 2`. -/
theorem uvChartWordWeight_mul_decay_le {κ s H a R : ℝ} (hH : 0 < H) (hκ : 0 ≤ κ) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {T : RGTorusShape} (hT : rgTorusShapeNorm T ≤ H)
    (hR : (T.scale : ℝ) / (24 * H) ≤ R) (ha : κ * Real.sqrt (48 * H ^ 2) ≤ a / 2) {d : ℕ}
    (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)) :
    uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z *
        Real.exp (-(a * Real.sqrt (s * R))) ≤ Real.exp (-((a / 2) * Real.sqrt (s * R))) :=
  (mul_le_mul_of_nonneg_right (uvChartWordWeight_le_exp_torus hκ hs0 hs1 hT z)
      (Real.exp_nonneg _)).trans
    (uvChartExponent_absorb_torus hH hκ hs0 le_rfl hR ha)

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
