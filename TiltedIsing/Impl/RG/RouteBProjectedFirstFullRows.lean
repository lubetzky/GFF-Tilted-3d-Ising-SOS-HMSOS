-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedFirstJointEquality
public import TiltedIsing.Impl.RG.RouteBProjectedLocalExchange

/-! # Absolute shell-one singleton rows -/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The full shell-one row is summable if the normalized inherited trimmed
prefix has absolute joint mass and the local insertion has absolute anchor
mass. The latter is exchanged over field positions using its exact support. -/
theorem packet8RouteBProjected_firstFullRows_of_trimmedPrefix_and_localAnchor
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (t : Fin 3)
    (R : ℝ) (A : ℤ × ℤ → ℂ) (φ : JetLowFamily R 2)
    (hcarry : ∀ a b : Fin 4, Summable (fun p : (ℤ × ℤ) × (Fin 2 → Pt) =>
      ‖sourceRGRawNormalize (1 + KernelChart.z ((packet8NativeRunYPhysical T).toPrimitive.state 1).1)
        ((packet8NativeRunYPhysical T).toPrimitive.sourcePrefix 1 ((p.1, t), []))
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))‖))
    (hlocal : ∀ a b : Fin 4, Summable (fun z : ℤ × ℤ =>
      ‖A z * sourceLocal (z, t) ((packet8NativeRunYPhysical T).source 1 (z, t))
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (anchor (z, t))‖)) :
    Summable (fun p : (ℤ × ℤ) × (Fin 2 → Pt) => ‖∑ a : Fin 4, ∑ b : Fin 4,
      (packet8NativeRunYPhysical T).toPrimitive.sourcePrepared 1 [(p.1, t)]
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))‖) := by
  apply summable_norm_iff.mpr
  apply summable_sum
  intro a ha
  apply summable_sum
  intro b hb
  have hl := routeB_sourceLocal_weighted_absolute_exchange
    (fun z => (z, t)) (fun z => (packet8NativeRunYPhysical T).source 1 (z, t))
    (fun i => (![a, b] i, JetMultiIndex.zero)) A
    (fun q => ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (q i)) (hlocal a b)
  have hh := (hcarry a b).of_norm.add hl.of_norm
  apply hh.congr
  intro p
  simp only [Item5PrimitivePrefix.sourcePrepared, KernelChart.sourceInput,
    ne_eq, one_ne_zero, not_false_eq_true, and_self, ite_true, sourceRGRawAdd, add_mul]
  rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
