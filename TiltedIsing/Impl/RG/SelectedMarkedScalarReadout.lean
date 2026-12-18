-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVProbeWord
public import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import Mathlib.Tactic

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.RG
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

theorem nativeUVLowestModeTest_zero_eq_components
    (w : ℤˣ) (β : Fin 2 → Bool × Bool)
    (y : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) :
    nativeUVLowestModeTest 0 w β y =
      (if (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = true ∧ (β 1).2 = false then (1 : ℂ)
       else if (β 0).1 = decide (w = 1) ∧ (β 1).1 = decide (w = 1) ∧
          (β 0).2 = false ∧ (β 1).2 = true then -1 else 0) := by
  classical
  have hp (b : Bool) (i : Fin 2) :
      nativeUVLowestModePhase 0 w β y b i =
        if decide (w = 1) = (β i).1 ∧ b = !(β i).2 then 1 else 0 := by
    simp [nativeUVLowestModePhase, referenceDensityTorusRawFourierPhase,
      referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum,
      referenceDensityModeCoordinate]
  simp only [nativeUVLowestModeTest, hp]
  cases hχ : decide (w = 1) <;>
    cases h0 : (β 0).1 <;> cases h1 : (β 0).2 <;>
    cases h2 : (β 1).1 <;> cases h3 : (β 1).2 <;>
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
