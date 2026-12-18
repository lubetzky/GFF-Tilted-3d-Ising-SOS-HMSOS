-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerExactCompactOmission

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Packet3 Transfer
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The exact compact chart required by the scoped atomic remerge. -/
theorem packet10_remergeChartOn_of_approvedInputs
    (hP : HoneycombTorusParitySignInput) (hBulk : WeightedBulkLocalStatisticsInput)
    (hL : FreeLiquidLawExistenceInput) (hBrouwer : BrouwerFixedPointInput)
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    ∀ (F : Family) (hF : Admissible F), ∃ C : Packet10SectorLawChartInputsOn F,
      C.weights = s8PreparedWeightSet_exactChart F hF := by
  intro F hF
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  obtain ⟨D, hWeights, _⟩ := packet10_stoppedProducersOn_exactChart_of_approvedInputs
    F hF sites hL hP hBulk hBrouwer hPrinted hksw
  exact ⟨D.toPacket10SectorLawChartInputsOn, hWeights⟩

#check packet10_remergeChartOn_of_approvedInputs

end TiltedIsing.Impl.RG.Weak51
