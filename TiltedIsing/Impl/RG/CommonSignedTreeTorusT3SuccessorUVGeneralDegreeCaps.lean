-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! # The scale cap of the general-degree long mass depends on `ρ` and not conversely

The general-degree long mass (`uvTaggedNative_longMass_le_of_quotientMass_and_incidentCap_allDegrees`)
has no test mass, hence no cap `κCap` on the exponent `κ`; the weight `ρ^degree` of the chart enters
only through the parameter `t = ρ √s G` of the activity reserve `η + 2 t (4e⁴) + 2 v ≤ rate`. The
reserve is a smallness of the scale `s`, with an explicit threshold depending on `ρ`, so that the
caps come in the order of the selection: the exponent `κ` and the weight `ρ` first, then the cap on
the scale of the member. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

/-- The activity reserve at `t = ρ √s G` holds for every scale below an explicit threshold that
depends on `ρ`, `G` and the margin `rate - η - 2 v`, and on nothing chosen after the scale. -/
theorem uvGeneralDegree_reserve_of_scale_le {η v rate ρ G s : ℝ} (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hs : 0 ≤ s) (hm : η + 2 * v < rate)
    (hcap : s ≤ ((rate - η - 2 * v) / (8 * Real.exp 4 * ρ * G + 1)) ^ 2) :
    η + 2 * ((ρ * Real.sqrt s * G) * (4 * Real.exp 4)) + 2 * v ≤ rate := by
  have hc : 0 ≤ 8 * Real.exp 4 * ρ * G := by positivity
  have hpos : 0 < 8 * Real.exp 4 * ρ * G + 1 := by linarith
  have hm' : 0 ≤ (rate - η - 2 * v) / (8 * Real.exp 4 * ρ * G + 1) :=
    div_nonneg (by linarith) hpos.le
  have h1 : Real.sqrt s ≤ (rate - η - 2 * v) / (8 * Real.exp 4 * ρ * G + 1) := by
    calc Real.sqrt s ≤ Real.sqrt (((rate - η - 2 * v) / (8 * Real.exp 4 * ρ * G + 1)) ^ 2) :=
          Real.sqrt_le_sqrt hcap
      _ = _ := Real.sqrt_sq hm'
  have h2 : (8 * Real.exp 4 * ρ * G + 1) * Real.sqrt s ≤ rate - η - 2 * v := by
    have := mul_le_mul_of_nonneg_left h1 hpos.le
    rwa [mul_div_cancel₀ _ hpos.ne'] at this
  have h3 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg _
  nlinarith [h2, h3]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
