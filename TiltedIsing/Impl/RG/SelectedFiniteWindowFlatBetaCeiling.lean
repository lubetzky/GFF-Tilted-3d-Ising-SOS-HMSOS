-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTransferStatement
public import TiltedIsing.Impl.Reference.C3QuarticFlatGate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison

/-! # The trial flat-beta scale ceiling for the stopped selection -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- A single positive scale ceiling supplies the constant-trial beta estimate on
the packet member of any selection satisfying it. The chart, depth and
trial value are quantified after the coupling radius and estimate constant. -/
theorem packet8SelectedFiniteWindow_flatBeta_of_scaleCeiling
    (support : P188.Pos) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > (0 : ℝ),
      ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
        (selection : P188.Selection F W support), selection.s.val ≤ S →
        ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
          ∀ (i : W.weights × DressedSourceParameter selection.s.val selection.b)
            (j : ℕ) (z : ℂ), ‖z‖ < r →
            ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart selection.P i) j
              (fun _ => z)‖ ≤ C * ‖z‖ ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support.val support.property
  obtain ⟨S, r, C, hS, _, hr, hC, hFlat⟩ :=
    packet7C3Selected_complexFlatBeta_of_printedLocalizationV2
      support.val support.property S₀ hS₀ hV2 hPrinted
  refine ⟨S, hS, ?_⟩
  intro F W selection hs
  exact ⟨r, C, hr, hC.le, hFlat W selection.s selection.b selection.P hs⟩

end TiltedIsing.Impl.RG.Weak51
