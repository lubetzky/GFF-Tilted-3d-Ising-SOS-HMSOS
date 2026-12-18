-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceTail
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5

import Mathlib.Tactic

/-! # Uniform tails in the positive-source endpoint budget -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal Topology

/-- The same degree and spatial cutoff pays for the entire source Taylor
sum in the endpoint difference budget, at its unchanged source radius. -/
theorem item5EndpointMass_sourceTruncationTail_le_of_reserve
    (U : SourceWord → Raw) (N : ℕ) (ρ : ℝ) {κ κWide b bWide s : ℝ}
    (hκ : κ ≤ κWide) (hb : 0 ≤ b) (hbWide : 0 < bWide) (hbb : b ≤ bWide) (hs : 0 < s) :
    item5EndpointMass (sourceTruncationTail U s N) κ b s ρ ≤
      ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) *
        item5EndpointMass U κWide bWide s ρ := by
  unfold item5EndpointMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro m
  have h := sourceTruncationTail_jointMass_le_of_reserve U N m hκ hb hbWide hbb hs
  calc
    _ ≤ ENNReal.ofReal (ρ ^ (m + 1)) *
        (ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) *
          ∑' n, jointSectorMass U κWide bWide s n m) := mul_le_mul_right h _
    _ = _ := by ac_rfl

/-- A common cutoff controls the entire initial marked difference budget
uniformly over the bounded family with the stronger endpoint weights. -/
theorem eventually_item5EndpointMass_sourceTruncationTail_lt_of_reserve
    (ρ : ℝ) {κ κWide b bWide s B ε : ℝ}
    (hκ : κ < κWide) (hb : 0 ≤ b) (hbWide : b < bWide) (hs : 0 < s) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ U : SourceWord → Raw,
      item5EndpointMass U κWide bWide s ρ ≤ ENNReal.ofReal B →
      item5EndpointMass (sourceTruncationTail U s N) κ b s ρ < ENNReal.ofReal ε := by
  have hb' := hb.trans_lt hbWide
  have hd := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hb hb'.le)
    ((div_lt_one hb').mpr hbWide)
  have ht := Real.tendsto_exp_atBot.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (sub_neg.mpr hκ))
  have hrate : Tendsto (fun N : ℕ =>
      ((b / bWide) ^ N + Real.exp ((κ - κWide) * (N : ℝ))) * max B 0) atTop (𝓝 0) := by
    simpa only [zero_add, zero_mul, Function.comp_def] using (hd.add ht).mul_const (max B 0)
  filter_upwards [(tendsto_order.1 hrate).2 ε hε] with N hN
  intro U hU
  refine (item5EndpointMass_sourceTruncationTail_le_of_reserve U N ρ
    hκ.le hb hb' hbWide.le hs).trans_lt ?_
  calc
    _ ≤ ENNReal.ofReal ((b / bWide) ^ N + Real.exp ((κ - κWide) * N)) *
        ENNReal.ofReal (max B 0) :=
      mul_le_mul_right (hU.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
    _ < _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff hε]
      exact hN

end TiltedIsing.Impl.RG.Packet3
