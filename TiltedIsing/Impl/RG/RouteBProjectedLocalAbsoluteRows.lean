-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalAllLabels
public import TiltedIsing.Impl.RG.RouteBProjectedLocalSpatialSum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Absolute summability of the tested local source rows -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- Each tested anchor row is absolutely summable. -/
theorem packet8RouteBProjected_localRow_norm_summable
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    (a b : Fin 4) (r R : ℝ) (A : ℤ × ℤ → ℂ)
    (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (![a, b] i)).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    Summable (fun z => ‖A z * (sourceLocal (z, t)
      (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
      2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
      ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (selectedPatchFourierCoord z))‖) :=
  (packet8RouteBProjected_localRow_hasSum_zero T j t a b r R A hA hr φ hs).summable.norm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
