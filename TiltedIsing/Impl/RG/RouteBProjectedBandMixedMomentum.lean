-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedSmearedTests
public import TiltedIsing.Impl.RG.RouteBProjectedMassMomentum

/-! # Band exclusion for a mixed local contact -/

public section

namespace TiltedIsing.Impl.RG

open Weak51

/-- A band-limited anchor profile vanishes at the total momentum of two
low field legs of opposite flavour. -/
theorem routeBBandProfile_mixedLocal_fourier_eq_zero
    (D : AdaptedInfraredCutoffData) (j : ℕ) {v u : Fin 2} (hvu : v ≠ u)
    (r : ℝ) (A : ℤ × ℤ → ℂ) (hA : RouteBBandProfile r A)
    (hr : r ≤ momentumTorusDistance (D.shell.p 0) (D.shell.p 1) / 8)
    (qB qW : ℝ × ℝ)
    (hB : momentumNorm ((movingNativeChart D).A qB) ≤
      2 * infraredScale (movingNativeChart D).shell j)
    (hW : momentumNorm ((movingNativeChart D).A qW) ≤
      2 * infraredScale (movingNativeChart D).shell j) :
    ∑' z, A z * renormalizedLatticeCharacter
      ((D.shell.p v - D.shell.p u) + (qB - qW)) (selectedPatchFourierCoord z) = 0 := by
  apply hA.2
  intro G hG
  by_contra hn
  have hp : ‖G - ((D.shell.p v - D.shell.p u) + (qB - qW))‖ ≤
      momentumTorusDistance (D.shell.p 0) (D.shell.p 1) / 8 := by
    rw [norm_sub_rev]
    exact (le_of_not_gt hn).trans hr
  apply routeB_mixedLocalMomentum_ne_reciprocal_on_halfChart D j hvu qB qW
    (G - ((D.shell.p v - D.shell.p u) + (qB - qW))) hB hW hp
  change InfraredReciprocalMomentum
    ((D.shell.p v - D.shell.p u) + (qB - qW) +
      (G - ((D.shell.p v - D.shell.p u) + (qB - qW))))
  convert hG using 1 <;> abel

end TiltedIsing.Impl.RG
