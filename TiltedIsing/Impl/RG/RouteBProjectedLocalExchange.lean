-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalAbsoluteRows

/-! # Absolute spatial exchange for local source rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- The source anchor uses the selected Fourier coordinates. -/
theorem routeB_source_anchor_coord (e : CoefficientRgEdge) :
    anchor e = selectedPatchFourierCoord e.1 := by
  ext <;> simp [anchor, selectedPatchFourierCoord, firstTreePlanarOccurrence, blackVertex]

/-- An absolutely summable anchor row remains summable before spatial contraction. -/
theorem routeB_sourceLocal_weighted_absolute_exchange
    {ι : Type*} (e : ι → CoefficientRgEdge)
    (c : ι → Fin 2 → Fin 2 → ℂ) (a : Fin 2 → JetLeg)
    (A : ι → ℂ) (f : (Fin 2 → Pt) → ℂ)
    (h : Summable (fun z => ‖A z * sourceLocal (e z) (c z) 2 a
      (fun _ => anchor (e z)) * f (fun _ => anchor (e z))‖)) :
    Summable (fun p : ι × (Fin 2 → Pt) =>
      ‖sourceLocal (e p.1) (c p.1) 2 a p.2 * (A p.1 * f p.2)‖) := by
  apply routeB_sourceLocal_absolute_exchange e c a (fun z x => A z * f x)
  apply h.congr
  intro z
  rw [mul_comm (A z) (sourceLocal _ _ _ _ _), mul_assoc]

end TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

/-- The smeared mixed local insertion is absolutely summable over anchors and positions. -/
theorem packet8RouteBProjected_localRow_spatial_norm_summable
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
    Summable (fun p : (ℤ × ℤ) × (Fin 2 → Pt) =>
      ‖sourceLocal (p.1, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (p.1, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) p.2 *
        (A p.1 * ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (p.2 i))‖) := by
  let e : (ℤ × ℤ) → CoefficientRgEdge := fun z => (z, t)
  let c : (ℤ × ℤ) → Fin 2 → Fin 2 → ℂ := fun z v u =>
    if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u
  let leg : Fin 2 → JetLeg := fun i => (![a, b] i, JetMultiIndex.zero)
  let f : (Fin 2 → Pt) → ℂ := fun x => ∏ i, φ.jetValue i (leg i) (x i)
  have h := packet8RouteBProjected_localRow_norm_summable T j t a b r R A hA hr φ hs
  have hh : Summable (fun z => ‖A z * sourceLocal (e z) (c z) 2 leg
      (fun _ => anchor (e z)) * f (fun _ => anchor (e z))‖) := by
    simpa only [e, c, leg, f, routeB_source_anchor_coord, mul_assoc] using h
  exact routeB_sourceLocal_weighted_absolute_exchange e c leg A f hh

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
