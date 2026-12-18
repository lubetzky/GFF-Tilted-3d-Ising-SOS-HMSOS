-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneComparison
public import TiltedIsing.Impl.Reference.PositionShellInstances

/-! # The plane input comparison with common outgoing contacts -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Giving both plane shells the same outgoing contacts can only improve
their signed mass comparison. The carry and Wick rows keep the same
normalization and incoming words. -/
theorem nativePositionShellRowsP_sub_mass_le_of_common_contacts
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (contacts : NativePositionWordLabels C) (D : AdaptedInfraredCutoffData)
    (g : ℂ) (j : ℕ) (κ ρ R : ℝ)
    (U V : NativePositionWords labels) (a aU aV : ∀ n, C n → ℂ) :
    let out := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j
    nativeJetPlaneFamilyMass (out.degree 0) κ ρ R R (out.directions 0)
        (rows U a 0 - rows V a 0) ≤
      nativeJetPlaneFamilyMass (out.degree 0) κ ρ R R (out.directions 0)
        (rows U aU 0 - rows V aV 0) := by
  intro out rows
  unfold nativeJetPlaneFamilyMass
  refine ENNReal.tsum_le_tsum fun lab => ?_
  cases lab with
  | carry => exact le_rfl
  | wick => exact le_rfl
  | contact lab =>
    have hEq : rows U a 0 (.contact lab) = rows V a 0 (.contact lab) := rfl
    rw [Pi.sub_apply, hEq, sub_self, VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero]
    exact zero_le

end TiltedIsing.Impl.Reference.Packet7R1
