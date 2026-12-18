-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityShortLagRowsProbe
import all TiltedIsing.Impl.RG.DensityShortLagRowsProbe
public import TiltedIsing.Impl.V2.TraceShortLagDressing

public import TiltedIsing.Impl.RG.DensityCountedShortLagOn


import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Finset Lozenge Packet3 Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.HoneycombParity TiltedIsing.Impl.Brouwer

open scoped Topology

local notation "X" => SourceRGRawSourceSpace

/-- Trace selection variant of the declaration at `DensityShortLagRowsProbe.lean`. -/
theorem packet8_shortLagLeaf_rows_of_countedRows_forTrace
    (hksw : KSWDraft.Theorem1Statement) (hPrinted : GMT17Proposition10Input) :
    let hBulk := weightedBulkLocalStatisticsInput_holds
    let hL := freeLiquidLawExistenceInput_holds
    let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
    let hε : 0 < ε := by dsimp [ε]; positivity
    let hsmall : Real.sqrt 1000 * ε ≤ 1 / 64 := by
      dsimp [ε]
      rw [mul_inv_le_iff₀ (by positivity)]
      nlinarith only [Real.sqrt_nonneg 1000]
    let hSelected (F : Family) (hF : Admissible F) :=
      traceShortLagPickV2_1_of_approvedInputs
        hF hL honeycombTorusParitySignInput_holds hBulk brouwerFixedPointInput_holds hksw hPrinted ε hε hsmall
    let I (F : Family) (hF : Admissible F) := (hSelected F hF).choose
    (hCountedRows : ∀ F (hF : Admissible F), Packet8CountedShortLagRowsOn (I F hF)) →
    ∀ F hF, ∃ K C θ E : ℝ, 1 ≤ C ∧ 0 < θ ∧ θ < (2 : ℝ) ^ (-(3 / 4 : ℝ)) ∧
      Packet8AtomicPhysicalShortLagOn (I F hF) K C θ E := by
  intro hBulk hL ε hε hsmall hSelected I hCountedRows F hF
  exact shortLagRows_of_countedRows (I F hF) (hCountedRows F hF)

end TiltedIsing.Impl.RG.Weak51
