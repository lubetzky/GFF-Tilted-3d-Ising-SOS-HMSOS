-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusWindingRelevance
import Mathlib.Tactic

/-! # Retain the source gain while paying the regular-shell winding cost -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The earliest winding mark can cost a relevance factor on its path
to the root while retaining the half-power source gain at the root.
The source order enters geometrically and the summation constant
precedes the chart, torus shape, source order and root scale
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem physicalT3_regularSource_winding_le_of_earliestShellRows
    (lo b c c' : ℝ) (hlo : 0 < lo) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape) (j m : ℕ)
        (L : ℝ) (hL : 0 ≤ L) (row : ℕ → ℂ),
        let s := infraredScale (physicalNativeShellChart A).shell
        let N : ℝ := (T.scale : ℕ)
        lo ≤ N * s j →
        (∀ l ≤ j, ‖row l‖ ≤
          L ^ m * (2 : ℝ) ^ (b * (l : ℝ)) * (2 : ℝ) ^ (-((j-l : ℕ) : ℝ) / 2) *
            Real.exp (-c * Real.sqrt (N * s (j-l)))) →
        ‖∑ l ∈ Finset.range (j+1), row l‖ ≤
          C * L ^ m * (2 : ℝ) ^ (-(j : ℝ) / 2) * Real.exp (-c' * Real.sqrt (N * s j)) := by
  obtain ⟨C, hC, hBudget⟩ := physicalTorusWinding_pays_relevance lo (b+1/2) c c' hlo hc' hcc'
  refine ⟨C, hC, ?_⟩
  intro A T j m L hL row s N hsize hrow
  let gain := L ^ m * (2 : ℝ) ^ (-(j : ℝ) / 2)
  let term (l : ℕ) : ℝ := (2 : ℝ) ^ ((b+1/2) * (l : ℝ)) * Real.exp (-c * Real.sqrt (N * s (j-l)))
  calc
    _ ≤ ∑ l ∈ Finset.range (j+1), ‖row l‖ := norm_sum_le _ _
    _ ≤ ∑ l ∈ Finset.range (j+1), gain * term l := by
      apply Finset.sum_le_sum
      intro l hl
      have hlj := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
      refine (hrow l hlj).trans_eq ?_
      have hPow : (2 : ℝ) ^ (b * (l : ℝ)) * (2 : ℝ) ^ (-((j-l : ℕ) : ℝ) / 2) =
          (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((b+1/2) * (l : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), Nat.cast_sub hlj]
        congr 1
        ring
      unfold gain term
      rw [mul_assoc (L ^ m) _ _, hPow]
      ring
    _ ≤ gain * (C * Real.exp (-c' * Real.sqrt (N * s j))) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hBudget A T j hsize) (by unfold gain; positivity)
    _ = _ := by unfold gain; ring

end TiltedIsing.Impl.RG.Packet3
