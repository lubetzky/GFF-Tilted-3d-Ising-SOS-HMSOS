-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.DefsAdmissible

import TiltedIsing.Impl.RG.Elementary
import Mathlib.Tactic

/-! # Relevance cost at the physical regular-torus scales

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The first finite-size defect is kept at its own scale
before charging the Taylor gains lost between that scale and the root.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- The winding exponential pays the loss of Taylor gains at all
earlier native shells. The constant precedes the chart and the torus. -/
theorem physicalTorusWinding_pays_relevance (cstar b c c' : ℝ)
    (hcstar : 0 < cstar) (hc' : 0 < c') (hcc' : c' < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : AdaptedInfraredCutoffData) (T : RGTorusShape) (j : ℕ),
        let D := physicalNativeShellChart A
        let N : ℝ := (T.scale : ℕ)
        let s := infraredScale D.shell
        cstar ≤ N * s j →
        (∑ l ∈ Finset.range (j + 1), (2 : ℝ) ^ (b * (l : ℝ)) *
           Real.exp (-c * Real.sqrt (N * s (j - l)))) ≤
          C * Real.exp (-c' * Real.sqrt (N * s j)) := by
  obtain ⟨C, hC⟩ := eq_winding_pays_relevance cstar b c c' hcstar hc' hcc'
  refine ⟨max C 1, zero_lt_one.trans_le (le_max_right _ _), ?_⟩
  intro A T j D N s hstop
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  refine le_trans (le_of_eq ?_) (hC (N * s j) hstop j)
  apply Finset.sum_congr rfl
  intro l hl
  have hlj : l ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  have hN : N * s (j - l) = (N * s j) * Real.exp ((l : ℝ) * Real.log 2) := by
    rw [mul_comm (l : ℝ), ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
      Real.rpow_natCast]
    dsimp [s, infraredScale]
    rw [show (2 : ℝ) ^ j = 2 ^ (j - l) * 2 ^ l by rw [← pow_add, Nat.sub_add_cancel hlj]]
    have hp : (2 : ℝ) ^ l ≠ 0 := by positivity
    have hq : (2 : ℝ) ^ (j - l) ≠ 0 := by positivity
    field_simp <;> ring
  rw [hN, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 2
  ring

end TiltedIsing.Impl.RG.Packet3

