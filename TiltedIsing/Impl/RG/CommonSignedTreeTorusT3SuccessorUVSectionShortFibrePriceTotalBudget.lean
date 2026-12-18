-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data

/-! # Strict total budget for the selected S-8 components -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped BigOperators NNReal

/-- Once the component budgets are fixed on the selected member, the total
budget can be fixed with strict slack before temperature. -/
theorem s8Selection_exists_strictTotalBudget
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (budgets : Fin 6 → ℝ≥0) :
    ∃ Buv : ℝ, (∑ l, s8ComponentBudget S budgets l) < Buv :=
  ⟨(∑ l, s8ComponentBudget S budgets l) + 1, lt_add_of_pos_right _ zero_lt_one⟩

end TiltedIsing.Impl.RG.Packet3
