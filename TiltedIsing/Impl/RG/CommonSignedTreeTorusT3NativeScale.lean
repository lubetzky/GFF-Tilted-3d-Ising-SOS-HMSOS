-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartScale
import Mathlib.Tactic

/-! # The bare-annulus index in the native T3 calculation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- Counting the bare annulus adds one to the regular source-prefix
index. The native scale at regular index `J` agrees with the outer
scale at `J + 1`, by the scale choice in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem physicalT3_nativeBareAnnulus (O : AdaptedInfraredCutoffData) (J : ℕ) :
    (J + 1) - 1 = J ∧
    infraredScale (physicalNativeShellChart (movingNativeChart O)).shell J =
      infraredScale O.shell (J + 1) := by
  refine ⟨Nat.add_sub_cancel J 1, ?_⟩
  rw [infraredScale_succ]
  change O.shell.dStar.val / 2 / (2 : ℝ)^J = (O.shell.dStar.val / (2 : ℝ)^J) / 2
  ring

end TiltedIsing.Impl.RG.Packet3
