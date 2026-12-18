-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTorusReflection
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedQuarterTurn
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySlopeSymmetry

/-! # Both signed symmetries of the actual auxiliary seed -/

public section

open Filter

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1

/-- Both seed identities hold throughout the positive evaluation periods.
Their conjunction supplies the seed binder in the auxiliary slope limit. -/
theorem finiteWindowAuxiliarySeed_eventually_symmetries (w : Window) (hL : 1 ≤ w.L) (g : ℝ) :
    ∀ᶠ B : {S : ℝ // 0 < S} in comap Subtype.val atTop,
      nativeQuarterTurnAction (packet7InitialRadius_pos w.D) B.property (seed w g B.val) =
          seed w g B.val ∧
      nativeChiralReflectionAction (packet7InitialRadius_pos w.D) B.property (seed w g B.val) =
          seed w g B.val :=
  Eventually.of_forall fun B =>
    ⟨finiteWindowAuxiliarySeed_quarterTurn w hL g B.val B.property,
      finiteWindowAuxiliarySeed_reflection w hL g B.val B.property⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
