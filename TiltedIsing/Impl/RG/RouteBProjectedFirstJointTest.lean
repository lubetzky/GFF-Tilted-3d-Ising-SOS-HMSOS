-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalJointLabels
public import TiltedIsing.Impl.RG.RouteBProjectedFirstPrepared

/-! # First prepared singleton on the joint test -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- At the first positive shell the two prepared singleton rows agree after
the absolutely convergent joint anchor and position test. -/
theorem packet8RouteBProjected_firstPrepared_joint_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell 0) :
    HasSum (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ a : Fin 4, ∑ b : Fin 4,
      sourceRGRawSub
        ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)])
        ((packet8NativeRunYPhysical T).withoutLocalMass.toPrimitive.sourcePrepared 1 [(p.1, t)])
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) 0 := by
  have h := packet8RouteBProjected_localJointLabelSum_hasSum_zero T 0 t r R A hA hr φ hs
  convert h using 1
  funext p
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb'
  apply congrArg (fun z : ℂ => z * (A p.1 * ∏ i,
    φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i)))
  rw [(packet8NativeRunYPhysical T).sourcePrepared_one_sub_withoutLocalMass_singleton]
  simp only [sourceRGRawSub, ← item5_sourceLocal_sub]
  apply congrArg (fun f => sourceLocal (p.1, t) f 2
    (fun i => (![a, b] i, JetMultiIndex.zero)) p.2)
  funext v u
  by_cases hvu : v = u <;> simp [hvu]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
