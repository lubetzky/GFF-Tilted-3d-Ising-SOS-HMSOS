-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3Statements
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeCaps

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Lozenge Packet3 Weak51

/-- The selected stop gives the lower scale guard at every regular
comparison, and the initial selected scale gives the upper guard. -/
theorem stoppedPlanarScaleBounds_of_terminalGeometry
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S)
    (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart T.outer)
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated) selected J lo hi) :
    ∀ j ≤ J, lo ≤ (S.scale : ℝ) * infraredScale T.native.shell j ∧
      infraredScale T.native.shell j ≤ T.scale.val / 2 := by
  intro j hj
  have hStop : lo ≤ (S.scale : ℝ) * infraredScale T.native.shell J := hGeo.2.1
  refine ⟨stop_of_le T.native.shell (Nat.cast_nonneg _) hj hStop, ?_⟩
  rw [← T.nativeScale_zero_eq]
  exact infraredScale_le_of_le T.native.shell (Nat.zero_le j)

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt
