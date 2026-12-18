-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalJointCancellation

/-! # Joint anchor and position cancellation over field labels -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The complete two-field local insertion cancels on the joint anchor and
position index, with the two field labels summed before the infinite sum. -/
theorem packet8RouteBProjected_localJointLabelSum_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    HasSum (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ a : Fin 4, ∑ b : Fin 4,
      sourceLocal (p.1, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (p.1, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) 0 := by
  have h (a : Fin 4) : HasSum (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ b : Fin 4,
      sourceLocal (p.1, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (p.1, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) 0 := by
    simpa only [Finset.sum_const_zero] using
      (hasSum_sum (s := Finset.univ) fun b _ =>
        packet8RouteBProjected_localRow_joint_hasSum_zero T j t a b r R A hA hr φ (fun i => hs i _))
  simpa only [Finset.sum_const_zero] using
    (hasSum_sum (s := Finset.univ) fun a _ => h a)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
