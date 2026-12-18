-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandSwappedLowJets
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import Mathlib.Tactic

/-! # Exterior rows of the removed local source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

/-- At the source anchor, the alternating local insertion consists of the
black-white row and its signed reversed row. -/
theorem routeB_sourceLocal_onSite (e : CoefficientRgEdge) (u : Fin 2 → Fin 2 → ℂ)
    (l : Fin 2 → JetLeg) (hj : ∀ i, (l i).2 = JetMultiIndex.zero) :
    sourceLocal e u 2 l (fun _ => anchor e) =
      if (l 0).1.val % 2 = 0 ∧ (l 1).1.val % 2 = 1 then
        u (infraredLabelFlavor (l 0).1) (infraredLabelFlavor (l 1).1)
      else if (l 1).1.val % 2 = 0 ∧ (l 0).1.val % 2 = 1 then
        -u (infraredLabelFlavor (l 1).1) (infraredLabelFlavor (l 0).1)
      else 0 := by
  classical
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap (0 : Fin 2) 1} : Finset _) := by decide
  have hz (π : Equiv.Perm (Fin 2)) :
      (fun _ : Fin 2 => anchor e - anchor e) ∘ π = 0 := by
    funext i
    exact sub_self _
  simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, sourceBilinearAlternating,
    jetKernelOneStepAlternating, hz, hperm, Finset.sum_insert hnot,
    Finset.sum_singleton, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hj, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg, neg_one_mul]
  simp only [and_true]
  by_cases h₀ : (l 0).1.val % 2 = 0 ∧ (l 1).1.val % 2 = 1
  · simp [h₀]
  · by_cases h₁ : (l 1).1.val % 2 = 0 ∧ (l 0).1.val % 2 = 1 <;>
      simp [h₀, h₁]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open MeasureTheory

/-- The canonical row of the actual removed local insertion cancels after
smearing and testing with low-field jets. -/
theorem packet8RouteBProjected_localCanonicalRow_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    {v u : Fin 2} (hvu : v ≠ u) (r R : ℝ) (A : ℤ × ℤ → ℂ)
    (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (![jetBlackLabel v, jetWhiteLabel u] i)).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    HasSum (fun z => A z * (sourceLocal (z, t)
      (fun a b => if a = b then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) a b)
      2 (fun i => (![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero))
      (fun _ => anchor (z, t)) *
      ∏ i, φ.jetValue i (![jetBlackLabel v, jetWhiteLabel u] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  have h := packet8RouteBProjected_removedLocal_lowJets_hasSum_zero T j t hvu r R A hA hr φ hs
  apply h.congr_fun
  intro z
  rw [routeB_sourceLocal_onSite _ _ _ (by intro i; rfl)]
  fin_cases v <;> fin_cases u <;>
    simp_all [jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]

/-- The reversed exterior row carries the opposite sign and has the
same vanishing smeared sum. -/
theorem packet8RouteBProjected_localSwappedRow_hasSum_zero
    {F : Family} {β x y d : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights}
    (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ) (t : Fin 3)
    {v u : Fin 2} (hvu : v ≠ u) (r R : ℝ) (A : ℤ × ℤ → ℂ)
    (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (T.native.shell.p 0) (T.native.shell.p 1) / 8)
    (φ : JetLowFamily R 2)
    (hs : ∀ i, ∀ᵐ q ∂(φ i (![jetWhiteLabel u, jetBlackLabel v] i)).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j) :
    HasSum (fun z => A z * (sourceLocal (z, t)
      (fun a b => if a = b then 0 else (packet8NativeRunYPhysical T).source (j + 1) (z, t) a b)
      2 (fun i => (![jetWhiteLabel u, jetBlackLabel v] i, JetMultiIndex.zero))
      (fun _ => anchor (z, t)) *
      ∏ i, φ.jetValue i (![jetWhiteLabel u, jetBlackLabel v] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  have h := (packet8RouteBProjected_removedLocal_swappedLowJets_hasSum_zero T j t hvu r R A hA hr φ hs).neg
  simp only [neg_zero] at h
  apply h.congr_fun
  intro z
  rw [routeB_sourceLocal_onSite _ _ _ (by intro i; rfl)]
  fin_cases v <;> fin_cases u <;>
    simp_all [jetBlackLabel, jetWhiteLabel, infraredLabelFlavor]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
