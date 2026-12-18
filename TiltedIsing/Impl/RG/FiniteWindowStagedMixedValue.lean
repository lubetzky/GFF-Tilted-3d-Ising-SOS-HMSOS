-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedCoefficientRead
import TiltedIsing.Impl.RG.FiniteWindowStagedMixedSlot

/-! # The mixed value of the staged base tuple -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference

/-- The mixed connected tuple is presented by the root-frame retained
coefficients on the mask. The source direction may occupy any slot. -/
theorem packet9StagedMixedValueRead_holds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    Packet9StagedMixedValueRead P := by
  intro i g j L hL N w _ _ r _ pos t₀ ts tt ν hfin S hS
  rw [stagedMixedTuple_eq_at_zero]
  exact stagedMixedTuple_coord_eq_retainedCoefficients_zero w g j t₀ ts S hS.1 hfin

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
