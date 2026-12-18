-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.RG.CriticalFlowPrintedAdapter

/-! # The real flat quartic bound on the charts

§5.7.1 [`sec:sharp-source-flow`]. The comparison gate is evaluated on the
genuine prescribed trajectory supplied by GMT17 Proposition 10.
-/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The reference flat increment has the half-rate bound, uniformly on the
 chart family below a common scale cap. -/
theorem packet7C3Selected_flatBeta_of_printedLocalization
    (support : ℝ) (hsupport : 0 < support) (S : ℝ) (hS : 0 < S)
    (hLocalization : GMT17Printed.ReferenceLocalizationComparison
      (physicalPacketFourNativeCharts support S))
    (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S' r C : ℝ, 0 < S' ∧ S' ≤ S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S' →
        ∀ i : W.weights × DressedSourceParameter s.val b,
          ∀ (t : ℝ), |t| ≤ r → ∀ j : ℕ,
            |normalizedPureReferenceBeta (packet7C3SelectedChart P i) (fun _ => t) j| ≤
              C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
  have hTrajectory := physicalPacketFour_trajectoryComparison_of_printedLocalization
    support hsupport ⟨S, hS, hLocalization⟩ hPrinted
  obtain ⟨S', r, C, hS', hr, hC, hflat⟩ :=
    physicalPacketFour_flatReferenceCancellation_of_trajectoryComparison support hsupport hTrajectory
  refine ⟨min S' S, r, C, lt_min hS' hS, min_le_right _ _, hr, hC, ?_⟩
  intro W s b P hs i
  exact hflat W s b P (hs.trans (min_le_left _ _)) i.1 i.2

end TiltedIsing.Impl.Reference
