-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessReduction

/-! # Witness scale positivity for arbitrary real parameter -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Whenever the witness radius is positive, the row cutoff is at least one. -/
theorem interfaceHistoryLength_ge_one_of_radius_pos (β : ℝ) (hR : 0 < historyRadius β) :
    1 ≤ historyLength β := by
  have hn : β ≠ 0 := by
    intro hβ
    subst β
    simp [historyRadius] at hR
  have hp : 0 < β ^ (1 / 10 : ℝ) := by
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · rw [Real.rpow_def_of_neg hneg]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    · exact Real.rpow_pos_of_pos hpos _
  have hc : 1 ≤ ⌈β ^ (1 / 10 : ℝ)⌉₊ := Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr (by simpa using hp))
  unfold historyLength
  exact_mod_cast hc

end
end TiltedIsing.Impl.Transfer
