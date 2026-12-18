-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessMarkedTreeENNReal

/-! # Finiteness of the marked rooted-tree bound -/

public section
namespace TiltedIsing.Impl.Transfer

/-- The numerical smallness hypothesis also gives the finiteness required to apply
`witnessUnitSpatialKernel_norm_le_of_rates`. The positive `m` may be any upper
bound on the marked rate, including when that rate itself vanishes. -/
theorem witnessMarkedTreeDenominator_ne_top_of_rates
    (b m o G u : ℝ) (hb : 0 < b) (hm : 0 < m) (ho : 0 ≤ o)
    (hob : o ≤ b) (hG : 0 ≤ G) (hu : 0 < u) (hsmall : 16 * G * b ≤ u) :
    ((ENNReal.ofReal o + ENNReal.ofReal (b / m) * ENNReal.ofReal m) /
      (1 - 4 * (ENNReal.ofReal G *
        (ENNReal.ofReal o + ENNReal.ofReal (b / m) * ENNReal.ofReal m) /
        ENNReal.ofReal u))) ≠ ⊤ := by
  have h := witnessMarkedTreeENNRealBound_of_rates b m o G u hb hm ho hob hG hu hsmall
  intro ht
  rw [ht] at h
  have hn : (ENNReal.ofReal (b / m))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have ht' : (ENNReal.ofReal (b / m))⁻¹ * ⊤ = ⊤ := ENNReal.mul_top hn
  rw [ht'] at h
  exact ENNReal.ofReal_ne_top (top_le_iff.mp h)

end TiltedIsing.Impl.Transfer
