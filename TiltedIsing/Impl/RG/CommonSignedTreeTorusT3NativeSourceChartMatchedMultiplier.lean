-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridRatio

/-! # Multiplier identification before quotient sampling -/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Weak51 Packet3

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The prefix used by the physical sourced chart has the native shell
symbol as a function on plane momenta, before taking its grid covariance. -/
theorem nativeChartHybridMultiplier_eq_shells
    (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched) (j : ℕ) :
    let A := movingNativeChart T.outer
    let u := PhysicalT2BulkHistory.state A T.compensated
    let z : ConditionalRenormalizedTreesHistoryCoordinates j :=
      match j with
      | 0 => fun _ => (((u 0).1 0).1, 0)
      | k + 1 => (u (k + 1)).1
    criticalComplexShells T.native (physicalShellRatio z) false j = T.shells j := by
  intro A u z
  apply (T.shells_eq_criticalComplexShells (physicalShellRatio z) j ?_ ?_).symm
  · cases j with
    | zero => simp [z, physicalShellRatio, T.normalization.z_zero]
    | succ k => exact T.nativeState_shellRatio_eq hM (k + 1) (k + 1) le_rfl
  · intro k _ hk
    cases j with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ j => exact T.nativeState_shellRatio_eq hM (j + 1) k hk.le

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
