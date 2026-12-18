-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.HistoryScales

/-! # Interface history budget -/

@[expose] public section

namespace TiltedIsing.Impl.Interface

/-- The interface budget (B_I=2B_β) for low cost, high cost, and witness size
(§4 [`sec:model-grassmann`]). -/
noncomputable abbrev interfaceHistoryBudget (β : ℝ) : ℝ :=
  2 * Sos.historyBudget β

theorem interfaceHistoryBudget_nonneg (β : ℝ) : 0 ≤ interfaceHistoryBudget β := by
  unfold interfaceHistoryBudget Sos.historyBudget
  positivity

theorem historyBudget_le_interfaceHistoryBudget (β : ℝ) :
    Sos.historyBudget β ≤ interfaceHistoryBudget β := by
  have hB : 0 ≤ Sos.historyBudget β := by unfold Sos.historyBudget; positivity
  change Sos.historyBudget β ≤ 2 * Sos.historyBudget β
  linarith

theorem interfaceHistoryBudget_pos {β : ℝ} (hβ : 0 < β) : 0 < interfaceHistoryBudget β := by
  have hB : 0 < Sos.historyBudget β := by
    unfold Sos.historyBudget
    exact_mod_cast Nat.ceil_pos.mpr (Real.sqrt_pos.2 hβ)
  exact hB.trans_le (historyBudget_le_interfaceHistoryBudget β)

end TiltedIsing.Impl.Interface
