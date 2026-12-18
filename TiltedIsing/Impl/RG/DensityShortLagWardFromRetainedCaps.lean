-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagChecklist
public import TiltedIsing.Impl.RG.DensityWardAnchoredShellProfile
public import TiltedIsing.Impl.Reference.W4FirstShellQuarticInput12
import TiltedIsing.Impl.RG.DensityShortLagWardTestsOnSubdisc
import TiltedIsing.Impl.RG.DensityShortLagWardColumnsFromPrices
import TiltedIsing.Impl.RG.DensityWardSelectedAnchoredRows

public section

open MeasureTheory Metric
open TiltedIsing.Impl.Reference GMT17Printed GMT20Parameters Packet7R1

namespace TiltedIsing.Impl.RG.Weak51

open FiniteWindow FiniteWindow.TwoRun FiniteWindow.TwoRun.PlaneContract

/-- The selected anchored shell profiles supply the continuity, column and
Ward clauses on a common subdisc of the endpoint disc. -/
theorem packet8_shortLagWardClauses_of_retainedCaps
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (hsupport : 0 < support)
    (hPrinted : GMT17Proposition10Input)
    (hR0 : s.val ≤
      (packet7C3SelectedR0WithIncrementRate_of_proposition10 support hsupport hPrinted).choose_spec.2.choose)
    (hVac : s.val ≤ (selectedNativeReceivingVacua_of_proposition10 support hsupport hPrinted).choose)
    (hCarry : s.val ≤ (selectedNativeAllDepthComparison_of_proposition10 support hsupport hPrinted).choose)
    (hs : s.val ≤ (selectedNativeMovingMarkedMassScale support hsupport hPrinted).val)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (i₀ : W.weights × DressedSourceParameter s.val b) (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    {rNative : ℝ} {rho : (W.weights × DressedSourceParameter s.val b) → ℤˣ → ℂ → ℂ}
    (hrNative : 0 < rNative)
    (hDisc : Packet7C3NativeOneSourceComplexDisc (packet7C3SelectedChart P) rNative rho) (R : ℝ) :
    let D := packet7C3SelectedChart P
    let endpoints := packet8_shortLagWardEndpointTests_of_selectedMember P
      (fun i => (packet7C3Parameters (D i)).toWard 0) hrNative R
    let uv := endpoints.choose_spec.2.2.choose
    let A := endpoints.choose_spec.2.2.choose_spec.choose
    ∃ r : ℝ, 0 < r ∧ r ≤ endpoints.choose ∧ ∃ S,
      Packet8ShortLagWardProfiles r R uv A S ∧
      Packet8ShortLagMovingColumns D rho r R S ∧
      Packet8ShortLagTerminalTests r R S ∧ Packet8ShortLagRealWard R r uv A S := by
  intro D endpoints uv A
  obtain ⟨d, hd, μ, ν, hμ, hν, hRows⟩ :=
    selectedWardAnchoredRows_of_retainedCaps P hsupport hPrinted hR0 hVac hs hRate
  obtain ⟨e, he, heEnd, hTests⟩ := packet8_shortLagWardTests_of_selectedAnchoredRows_onSubdisc
    P hsupport hPrinted hVac hCarry hRate i₀ ε hε hsmall hrNative R
  obtain ⟨m, hm, hMoving⟩ := selectedWardMovingColumns_of_anchoredRows_and_prices
    P hsupport hPrinted hs hDisc
  let r := min d (min e m)
  have hr : 0 < r := lt_min hd (lt_min he hm)
  have hre : r ≤ e := (min_le_right ..).trans (min_le_left ..)
  have hrm : r ≤ m := (min_le_right ..).trans (min_le_right ..)
  have hRowsAt i w g (hg : g ∈ ball (0 : ℂ) r) j :=
    hRows i w g (ball_subset_ball (min_le_left ..) hg) j
  obtain ⟨hContinuous, hTerminal, hReal⟩ := @hTests r hr hre μ ν hμ hν hRowsAt
  have hEnd := hre.trans heEnd
  obtain ⟨hUV, hAmplitude, _⟩ := endpoints.choose_spec.2.2.choose_spec.choose_spec
  refine ⟨r, hr, hEnd, _, ⟨?_, ?_, ?_⟩, ?_, hTerminal, hReal⟩
  · exact fun i w g hg => hUV i w g (ball_subset_ball hEnd hg)
  · exact fun i w g _ j => (hContinuous i w g j).continuousOn
  · exact fun i w g hg => hAmplitude i w g (ball_subset_ball hEnd hg)
  · exact @hMoving r R hrm μ ν hμ hν (fun i w g hg _ j => hRowsAt i w g hg j)

end TiltedIsing.Impl.RG.Weak51
