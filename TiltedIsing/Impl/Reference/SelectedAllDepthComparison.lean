-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.QuarticRestartEstimates
import TiltedIsing.Impl.Reference.SelectedOrdinaryQuarticRate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison

/-! # Selected native ordinary comparison from Proposition 10 -/

public section

open Metric

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- Proposition 10 supplies the selected native quartic increment rate and
the resulting R1 ordinary comparison on the same member. The disc and
bound are common to all selected charts of that member. -/
theorem selectedNativeAllDepthComparison_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      let D := packet7C3SelectedChart P
      ∃ d A : ℝ, 0 < d ∧ 0 < A ∧ ∀ i,
        (∀ g : ℝ, |g| < d → ∀ j, (nativeDivisor (D i) g j).im = 0 ∧
          ‖nativeDivisor (D i) g j - 1‖ < 1) ∧
        (∀ j, DifferentiableOn ℂ (nativeCarry (D i) j) (ball 0 d)) ∧
        ∀ j g, g ∈ ball (0 : ℂ) d →
          ‖nativeCarry (D i) j g - 1‖ ≤ A * ‖g‖ ∧
          ‖nativeCarry (D i) (j + 1) g - nativeCarry (D i) j g‖ ≤ A * ‖g‖ * decay (1 / 2) ^ j := by
  obtain ⟨S₀, hS₀, hV2⟩ :=
    GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨Sr, hSr, hRestart⟩ := selectedNativeQuarticRestartEstimates_of_proposition10 support hsupport hPrinted
  obtain ⟨Sq, hSq, _, hRate⟩ :=
    packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
      support hsupport S₀ hS₀ (⟨Sr, hSr, fun _ _ _ P hs => hRestart P hs⟩) hV2 hPrinted
  obtain ⟨Sc, hSc, hComparison⟩ := selectedNativeAllDepthComparison_of_quarticIncrementRate support hsupport
  refine ⟨min Sq Sc, lt_min hSq hSc, ?_⟩
  intro W b s P hs
  exact hComparison P (hs.trans (min_le_right ..)) (hRate W s b P (hs.trans (min_le_left ..)))

end TiltedIsing.Impl.Reference.Packet7R1
