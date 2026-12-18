-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksCorrectionBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSelection
import Mathlib.Tactic

/-! # The simultaneous degree reserve for the rooted estimate -/

public section

namespace TiltedIsing.Impl.RG.P188

open Dimers Lozenge Packet3 Weak51 TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped ENNReal NNReal

/-- The source witness survives a degree floor covering the
product of the prescribed field weight, the residual Gram cost, the
color choices and the rooted-activity reserve. -/
theorem packet4_with_rootedDegreeReserve_of_externalInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet) (c : Pos)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) :
    ∃ support κF κG Ci Cg Co : Pos,
      ∀ cap : Pos, ∃ (S : Selection F W support) (R : ℝ≥0),
        S.s.val ≤ cap.val ∧ S.s.val ≤ 1 ∧
        2 * (4 * max 1 c.val * max 1 (Real.sqrt Cg.val)) * Real.exp 1 ≤ 16 / S.ε.val ∧
        0 < R ∧ R ≤ 1 ∧ Packet4 S κF R ∧
        Along S fun _ T =>
          let s := infraredScale T.outer.shell 0
          Nonempty (JetKernelTreeShellControl (pairing T) κG.val s Ci.val Cg.val) ∧
            ∀ l m : JetLeg × Pt, ‖(pairing T).value l m‖ *
              jetKernelOneStepLineWeight κG.val s (l.2 - m.2) ≤
              Co.val * s^(1 + (l.1.2.order + m.1.2.order)) := by
  classical
  choose capG κG Ci Cg Co hPair using (correctionPairingBudgets (F := F))
  let b (support : Pos) : Pos := ⟨
    2 * (4 * max 1 c.val * max 1 (Real.sqrt (Cg support).val)) * Real.exp 1,
    mul_pos (mul_pos (by norm_num) (mul_pos
      (mul_pos (by norm_num) (one_pos.trans_le (le_max_left _ _)))
      (one_pos.trans_le (le_max_left _ _)))) (Real.exp_pos _)⟩
  obtain ⟨support, κF, hSelect⟩ :=
    packet4_of_externalInputs F hF W b hexistence hparity hbulk hBrouwer hPrinted
  refine ⟨support, κF, κG support, Ci support, Cg support, Co support, ?_⟩
  intro cap
  let cap₀ : Pos := ⟨min cap.val (min 1 (capG support).val),
    lt_min cap.property (lt_min one_pos (capG support).property)⟩
  obtain ⟨S, R, hs, hb, hr, hr₁, hPacket⟩ := hSelect cap₀
  have hε := div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 16 by norm_num) S.ε.property.1.le
  have hreserve : (b support).val ≤ 16 / S.ε.val := hb.trans (by simpa [one_div] using hε)
  exact ⟨S, R, hs.trans (min_le_left _ _),
    hs.trans ((min_le_right _ _).trans (min_le_left _ _)), hreserve, hr, hr₁, hPacket,
    hPair support S (hs.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩

end TiltedIsing.Impl.RG.P188
