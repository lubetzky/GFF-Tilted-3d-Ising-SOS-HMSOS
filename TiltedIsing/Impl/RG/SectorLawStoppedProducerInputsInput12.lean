-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignment
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.SelectedAllDepthComparison

/-! # The GMT17 Proposition 10 cap for the stopped sector-law alignment -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- At fixed support, take the minimum of the inner R0 cap and the R1 cap
before selecting the member. This gives both chart estimates on that member. -/
theorem packet10_stoppedP188_packet7ScaleCap_of_proposition10
    (support : P188.Pos) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ cap : P188.Pos, ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
      (S : P188.Selection F W support), S.s.val ≤ cap.val →
      Packet7C3NativeCouplingSelection (packet7C3SelectedChart S.P) ∧
      ∃ r : ℝ, 0 < r ∧ ∀ i (g : ℝ), |g| < r → ∀ j,
        (nativeDivisor (packet7C3SelectedChart S.P i) g j).im = 0 ∧
          ‖nativeDivisor (packet7C3SelectedChart S.P i) g j - 1‖ < 1 := by
  obtain ⟨_, _, S₀, hS₀, _, hR0⟩ :=
    packet7C3SelectedR0WithIncrementRate_of_proposition10 support.val support.property hPrinted
  obtain ⟨S₁, hS₁, hR1⟩ :=
    selectedNativeAllDepthComparison_of_proposition10 support.val support.property hPrinted
  refine ⟨⟨min S₀ S₁, lt_min hS₀ hS₁⟩, ?_⟩
  intro F W S hs
  obtain ⟨_, _, _, hCoupling, _⟩ :=
    hR0 W S.s S.b S.P (hs.trans (min_le_left _ _))
  obtain ⟨r, _, hr, _, hCharts⟩ := hR1 S.P (hs.trans (min_le_right _ _))
  exact ⟨hCoupling, r, hr, fun i => (hCharts i).1⟩

/-- The GMT17 Proposition 10 input supplies the reference estimates on the stopped run once the
selection used to build its alignment satisfies the shared cap. -/
noncomputable def Packet10SectorLawStoppedProducerInputsForP8.of_alignment_of_proposition10
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputs F)
    (hRun : Packet10StoppedP188Alignment hF P)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hcap : hRun.selection.s.val ≤
      (packet10_stoppedP188_packet7ScaleCap_of_proposition10 hRun.support hPrinted).choose.val) :
    Packet10SectorLawStoppedProducerInputsForP8 F hF := by
  obtain ⟨hR0, hR1⟩ :=
    (packet10_stoppedP188_packet7ScaleCap_of_proposition10 hRun.support hPrinted).choose_spec
      hRun.selection hcap
  exact .of_alignment P hRun (packet7W4_selectedChart_discriminant_ge hRun.selection.P) hR0 hR1

end TiltedIsing.Impl.RG.Weak51
