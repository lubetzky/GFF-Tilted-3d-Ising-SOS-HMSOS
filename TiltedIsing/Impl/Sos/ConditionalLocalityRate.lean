-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosEnlargedCoefficients

/-! # The connecting-budget rate for SOS
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]: half of the thin enhancement, multiplied by half
of the source thin fraction, leaves a rate of order β^(3/10).
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open Filter Topology

/-- The source exponent survives the vanishing entropy correction and
the absolute rooted-pattern entropy, with constants independent of volume. -/
theorem sosLocality_connectingRate {c : ℝ} (hc : 0 < c)
    {b : ℝ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (C₀ : ℝ) :
    ∀ᶠ β : ℝ in atTop,
      1 ≤ (c * β^(2/5:ℝ)/2) * (historyThinThreshold β/2) -
        3*|b β| - Real.log C₀ ∧
      c/8 * β^(3/10:ℝ) ≤ (c * β^(2/5:ℝ)/2) * (historyThinThreshold β/2) -
        3*|b β| - Real.log C₀ := by
  have hp : Tendsto (fun β : ℝ => β^(3/10:ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hbt : ∀ᶠ β : ℝ in atTop, |b β| ≤ 1 :=
    (show Tendsto (fun β => |b β|) atTop (𝓝 (0:ℝ)) by simpa only [abs_zero] using hb.abs).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1:ℝ),hbt,
    hp.eventually (eventually_ge_atTop (8*(4+|Real.log C₀|)/c))] with β hβ hb hp
  have hβp : 0 < β := zero_lt_one.trans_le hβ
  have he : β^(2/5:ℝ) * historyThinThreshold β = β^(3/10:ℝ) := by
    unfold historyThinThreshold
    rw [← Real.rpow_add hβp]
    norm_num
  have hmain : (c*β^(2/5:ℝ)/2)*(historyThinThreshold β/2) = c/4*β^(3/10:ℝ) := by
    rw [show (c*β^(2/5:ℝ)/2)*(historyThinThreshold β/2) =
      c/4*(β^(2/5:ℝ)*historyThinThreshold β) by ring,he]
  rw [hmain]
  have hh : 8*(4+|Real.log C₀|) ≤ β^(3/10:ℝ)*c := (div_le_iff₀ hc).mp hp
  constructor <;> nlinarith [le_abs_self (Real.log C₀),abs_nonneg (Real.log C₀)]

end TiltedIsing.Impl.Sos
end
