-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonResponseDisc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer

/-- Choose the comparison chart radius inside both available prepared
discs and the running response disc, before any receiving frame. -/
theorem s8Stopped_comparisonPreparedRadii_of_prefix_and_diagonal
    (rPrefix rDiag rResponse cost : Finset CoefficientRgEdge → ℝ)
    (hPrefix : ∀ E, 0 < rPrefix E) (hDiag : ∀ E, 0 < rDiag E)
    (hResponse : ∀ E, 0 < rResponse E) :
    ∃ rReg rChart KReg : Finset CoefficientRgEdge → ℝ, ∀ E,
      0 < rReg E ∧ rReg E < rChart E ∧
      rChart E ≤ rPrefix E ∧ rChart E ≤ rDiag E ∧ rChart E ≤ 2 * rResponse E ∧
      0 < KReg E ∧ 2 * Real.exp 1 * max (cost E) 1 / rChart E ≤ KReg E := by
  let chart E := min (rPrefix E) (min (rDiag E) (2 * rResponse E))
  let K E := 2 * Real.exp 1 * max (cost E) 1 / chart E
  refine ⟨fun E => chart E / 2, chart, K, ?_⟩
  intro E
  have hChart : 0 < chart E := lt_min (hPrefix E) (lt_min (hDiag E)
    (mul_pos (by norm_num) (hResponse E)))
  have hCost : 0 < max (cost E) 1 := zero_lt_one.trans_le (le_max_right ..)
  exact ⟨half_pos hChart, half_lt_self hChart, min_le_left ..,
    (min_le_right ..).trans (min_le_left ..), (min_le_right ..).trans (min_le_right ..),
    div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos 1)) hCost) hChart, le_rfl⟩

end TiltedIsing.Impl.RG.Packet3
