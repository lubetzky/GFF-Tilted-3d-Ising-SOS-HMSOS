-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandLowSpectralExchange
import Mathlib.Tactic

/-! # Reversed exterior order for the mixed contact -/

public section
open MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- The same mixed contact vanishes with the two external test slots reversed. -/
theorem packet8RouteBProjected_removedLocal_swappedLowJets_hasSum_zero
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
    HasSum (fun z => A z * ((packet8NativeRunYPhysical T).source (j + 1) (z, t) v u *
      ∏ i, φ.jetValue i (![jetWhiteLabel u, jetBlackLabel v] i, JetMultiIndex.zero)
        (selectedPatchFourierCoord z))) 0 := by
  let ψ : JetLowFamily R 2 := fun i => φ (1 - i)
  have hs' : ∀ i, ∀ᵐ q ∂(ψ i (![jetBlackLabel v, jetWhiteLabel u] i)).spectralMeasure,
      momentumNorm ((movingNativeChart T.native).A (q.re, q.im)) ≤
        2 * infraredScale (movingNativeChart T.native).shell j := by
    intro i
    fin_cases i
    · simpa [ψ] using hs 1
    · simpa [ψ] using hs 0
  have h := packet8RouteBProjected_removedLocal_lowJets_hasSum_zero T j t hvu r R A hA hr ψ hs'
  apply h.congr_fun
  intro z
  simp [ψ, Fin.prod_univ_two, JetLowFamily.jetValue, mul_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
