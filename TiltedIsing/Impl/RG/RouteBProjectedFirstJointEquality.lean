-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstJointTest

/-! # First prepared singleton: equality of joint tested sums -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The first prepared singleton tests agree when both individual joint rows
is summable. Its projected counterpart then is summable as well. -/
theorem packet8RouteBProjected_firstPrepared_joint_eq_of_summable
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell 0)
    (hfull : Summable (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))))
 :
    (∑' p : (ℤ × ℤ) × (Fin 2 → Pt), ∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) =
    (∑' p : (ℤ × ℤ) × (Fin 2 → Pt), ∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).withoutLocalMass.toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) := by
  have hzero := packet8RouteBProjected_firstPrepared_joint_hasSum_zero T t r R A hA hr φ hs
  have hfun : (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ a : Fin 4, ∑ b : Fin 4,
      sourceRGRawSub ((packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)])
        ((packet8NativeRunYPhysical T).withoutLocalMass.toPrimitive.sourcePrepared 1 [(p.1, t)])
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) =
      (fun p => (∑ a : Fin 4, ∑ b : Fin 4,
        (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)]
          2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
          (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) -
        (∑ a : Fin 4, ∑ b : Fin 4,
        (packet8NativeRunYPhysical T).withoutLocalMass.toPrimitive.sourcePrepared 1 [(p.1, t)]
          2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
          (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i)))) := by
    funext p
    simp only [sourceRGRawSub, sub_mul, Finset.sum_sub_distrib]
  rw [hfun] at hzero
  have hproj := hfull.sub hzero.summable
  have hproj' : Summable (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).withoutLocalMass.toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) := by
    convert hproj using 1 <;> ext p <;> simp
  have heq := (hfull.hasSum.sub hproj'.hasSum).tsum_eq
  have hz := hzero.tsum_eq
  rw [heq] at hz
  exact sub_eq_zero.mp hz

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
