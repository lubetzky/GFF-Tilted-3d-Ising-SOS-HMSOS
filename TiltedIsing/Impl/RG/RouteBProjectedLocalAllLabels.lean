-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedLocalRows
import Mathlib.Tactic

/-! # Local mixed-source cancellation for arbitrary field labels -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open Packet3

private theorem local_labels_classify (a b : Fin 4) :
    (a = 0 ∧ b = 3) ∨ (a = 2 ∧ b = 1) ∨
    (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨
    (∀ (e : CoefficientRgEdge) (u : Fin 2 → Fin 2 → ℂ),
      sourceLocal e (fun v w => if v = w then 0 else u v w) 2
        (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor e) = 0) := by
  fin_cases a <;> fin_cases b <;>
    simp [routeB_sourceLocal_onSite, infraredLabelFlavor]

/-- Every fixed pair of external labels has a vanishing smeared local row. -/
theorem packet8RouteBProjected_localRow_hasSum_zero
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
    HasSum (fun z => A z * (sourceLocal (z, t)
      (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
      2 (fun i => (![a, b] i, JetMultiIndex.zero))
      (fun _ => anchor (z, t)) *
      ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  rcases local_labels_classify a b with h | h | h | h | h
  · obtain ⟨rfl, rfl⟩ := h
    exact packet8RouteBProjected_localCanonicalRow_hasSum_zero T j t (v := 0) (u := 1) (by decide) r R A hA hr φ hs
  · obtain ⟨rfl, rfl⟩ := h
    exact packet8RouteBProjected_localCanonicalRow_hasSum_zero T j t (v := 1) (u := 0) (by decide) r R A hA hr φ hs
  · obtain ⟨rfl, rfl⟩ := h
    exact packet8RouteBProjected_localSwappedRow_hasSum_zero T j t (v := 0) (u := 1) (by decide) r R A hA hr φ hs
  · obtain ⟨rfl, rfl⟩ := h
    exact packet8RouteBProjected_localSwappedRow_hasSum_zero T j t (v := 1) (u := 0) (by decide) r R A hA hr φ hs
  · have hz : (fun z => A z * (sourceLocal (z, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (selectedPatchFourierCoord z))) = 0 := by
      funext z
      simp only [h, zero_mul, mul_zero, Pi.zero_apply]
    rw [hz]
    exact hasSum_zero

/-- The finite sum over both field labels preserves the cancellation. -/
theorem packet8RouteBProjected_localLabelSum_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    (r R : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    HasSum (fun z => ∑ a : Fin 4, ∑ b : Fin 4,
      A z * (sourceLocal (z, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (selectedPatchFourierCoord z))) 0 := by
  have h (a : Fin 4) : HasSum (fun z => ∑ b : Fin 4,
      A z * (sourceLocal (z, t)
        (fun v u => if v = u then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) v u)
        2 (fun i => (![a, b] i, JetMultiIndex.zero)) (fun _ => anchor (z, t)) *
        ∏ i, φ.jetValue i (![a, b] i, JetMultiIndex.zero) (selectedPatchFourierCoord z))) 0 := by
    simpa only [Finset.sum_const_zero] using
      (hasSum_sum (s := Finset.univ) fun b _ =>
        packet8RouteBProjected_localRow_hasSum_zero T j t a b r R A hA hr φ (fun i => hs i _))
  simpa only [Finset.sum_const_zero] using
    (hasSum_sum (s := Finset.univ) fun a _ => h a)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
