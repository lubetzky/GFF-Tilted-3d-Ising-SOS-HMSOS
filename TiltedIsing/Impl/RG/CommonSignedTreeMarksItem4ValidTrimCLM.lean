-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidTaylorTrimCLM
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4ValidSineTrimCLM
import Mathlib.Tactic

/-! # Fixed remainder as a bounded linear map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Both fixed spatial trims use the same full kernel charts at a
sufficiently small spatial rate. -/
theorem KernelChart.fixedRem_exists_clm_of_valid
    (D : KernelChart)
    (hValid : ∀ j : ℕ, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ {κ : ℝ}, 0 < κ → κ ≤ cap →
      ∀ (j : ℕ) {b : ℝ} (hb : 1 ≤ b),
        let s := infraredScale D.shell (j + 1)
        let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
        let Q : JetKernelTreeNormParameters := ⟨Real.sqrt 2 * κ, b, s, zero_lt_one.trans_le hb, hs⟩
        let P : JetKernelTreeNormParameters := ⟨κ, b, s, zero_lt_one.trans_le hb, hs⟩
        ∃ L : JetKernelTreeFullSpace D.p Q →L[ℂ] JetKernelTreeFullSpace D.p P,
          ∀ V, (L V).val = D.rem (j + 1) V.val := by
  cases ht : D.loc with
  | taylor =>
    obtain ⟨c, hc, hL⟩ := D.taylorRem_exists_clm_of_valid ht hValid
    refine ⟨c, hc, ?_⟩
    intro κ hκ hk j b hb
    exact hL hκ hk j (zero_lt_one.trans_le hb)
  | sine => exact D.sineRem_exists_clm_of_valid ht hValid

end TiltedIsing.Impl.RG.Packet3
