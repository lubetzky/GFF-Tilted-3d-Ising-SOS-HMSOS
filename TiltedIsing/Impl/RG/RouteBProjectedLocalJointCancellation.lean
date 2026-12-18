-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalExchange

/-! # Joint cancellation of the smeared local insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

theorem routeB_sourceLocal_weighted_spatial_hasSum
    (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ)
    (a : Fin 2 → JetLeg) (A : ℂ) (f : (Fin 2 → Pt) → ℂ) :
    HasSum (fun x => sourceLocal e c 2 a x * (A * f x))
      (A * (sourceLocal e c 2 a (fun _ => anchor e) * f (fun _ => anchor e))) := by
  have h := routeB_sourceLocal_spatial_hasSum e c a (fun x => A * f x)
  convert h using 1 <;> ring

end TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The local row cancels as an absolutely summable joint anchor-position series. -/
theorem packet8RouteBProjected_localRow_joint_hasSum_zero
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
    HasSum (fun p : (ℤ × ℤ) × (Fin 2 → Pt) =>
      sourceLocal (p.1, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (p.1, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))) 0 := by
  let f : (ℤ × ℤ) × (Fin 2 → Pt) → ℂ := fun p =>
    sourceLocal (p.1, t)
      (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (p.1, t) v u)
      2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
      (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))
  have hf : Summable f :=
    (packet8RouteBProjected_localRow_spatial_norm_summable T j t a b r R A hA hr φ hs).of_norm
  have hp (z : ℤ × ℤ) : HasSum (fun q => f (z, q))
      (A z * (sourceLocal (z, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (selectedPatchFourierCoord z))) := by
    simpa only [f, routeB_source_anchor_coord] using
      (routeB_sourceLocal_weighted_spatial_hasSum (z, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
        (fun i => (![a, b] i, JetMultiIndex.zero))
        (A z) (fun q => ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (q i)))
  have heq : (∑' p, f p) = 0 := by
    rw [hf.tsum_prod' (fun z => (hp z).summable)]
    simp only [(hp _).tsum_eq]
    exact (packet8RouteBProjected_localRow_hasSum_zero T j t a b r R A hA hr φ hs).tsum_eq
  have hh := hf.hasSum
  rw [heq] at hh
  exact hh

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
