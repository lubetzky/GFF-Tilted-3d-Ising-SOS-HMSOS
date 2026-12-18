-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSelection
public import TiltedIsing.Impl.Reference.SelectedOrdinaryInputBound
import TiltedIsing.Impl.Reference.C3QuarticIncrementRate

/-! # Selected R0 rate for the R1 ordinary input -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The selected native R0 export supplies the quartic increment premise of
the split R1 invariant. The eligible scale cap is the one from R0, and each
eligible member uses the radius of its R0 disc (§5.7.1 [`sec:sharp-source-flow`]). -/
theorem packet7R0QuarticIncrementRate_on_selectedMember_of_printedLocalizationV2_and_restartEstimates
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hRestart : ∃ Sᵤ > 0, ∀ (W : CoefficientRgCompactLiquidWeightSet)
      (s : {x : ℝ // 0 < x}) (b : ℝ) (P : VacuumPacketOneMember W support s b), s.val ≤ Sᵤ →
        Packet7C3NativeQuarticRestartEstimates (packet7C3SelectedChart P))
    (hLocalization : GMT17Printed.ReferenceLocalizationComparisonV2
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S' : ℝ, 0 < S' ∧ S' ≤ S ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
          Packet7R0QuarticIncrementRate (packet7C3SelectedChart P) := by
  obtain ⟨S', hS', hCap, hMember⟩ :=
    packet7C3SelectedR0_quarticIncrementRate_of_printedLocalizationV2_and_restartEstimates
      support hsupport S hS hRestart hLocalization hPrinted
  refine ⟨S', hS', hCap, ?_⟩
  intro W s b P hs
  obtain ⟨R, hR, hRate, _⟩ := hMember W s b P hs
  exact packet7R0QuarticIncrementRate_of_ball hR hRate

end TiltedIsing.Impl.Reference.Packet7R1
