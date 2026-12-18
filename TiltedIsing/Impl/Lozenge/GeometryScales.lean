-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryFatness
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Rounded witness scales

The integer rounding in Proposition 3.6 [`prop:stack-witness`] is made explicit by ceilings, as
specified again in eq. (3.7) [`eq:history-scales`]. The encoding scale is floor(sqrt R), the proof of Proposition 3.6 [`prop:stack-witness`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Filter Asymptotics Topology

/-- The rounded power scales of Proposition 3.6 [`prop:stack-witness`]; eq. (3.7) [`eq:history-scales`]. -/
noncomputable def witnessPowerScale (a β : ℝ) : ℝ := (⌈β ^ a⌉₊ : ℝ)

/-- Radius Rβ, Proposition 3.6 [`prop:stack-witness`]; eq. (3.7) [`eq:history-scales`]. -/
noncomputable def witnessRadius (β : ℝ) : ℝ := witnessPowerScale (1 / 100) β

/-- Long-row cutoff Lβ, Proposition 3.6 [`prop:stack-witness`]; eq. (3.7) [`eq:history-scales`]. -/
noncomputable def witnessLength (β : ℝ) : ℝ := witnessPowerScale (1 / 10) β

/-- Footprint threshold Bβ, Proposition 3.6 [`prop:stack-witness`]; eq. (3.7) [`eq:history-scales`]. -/
noncomputable def witnessBudget (β : ℝ) : ℝ := witnessPowerScale (1 / 2) β

/-- The integer encoding scale floor(sqrt R), the proof of Proposition 3.6 [`prop:stack-witness`]. -/
noncomputable def witnessEncodingScale (β : ℝ) : ℝ := (⌊Real.sqrt (witnessRadius β)⌋₊ : ℝ)

/-- Rounding a positive power changes it by a relative error tending to zero. -/
theorem witnessPowerScale_equivalent {a : ℝ} (ha : 0 < a) :
    witnessPowerScale a ~[atTop] (fun β : ℝ => β ^ a) :=
  isEquivalent_nat_ceil.comp_tendsto (tendsto_rpow_atTop ha)

/-- Every positive rounded power diverges. -/
theorem witnessPowerScale_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto (witnessPowerScale a) atTop atTop :=
  (witnessPowerScale_equivalent ha).symm.tendsto_atTop (tendsto_rpow_atTop ha)

/-- The floor-square-root encoding scale is asymptotic to β^(1/200). -/
theorem witnessEncodingScale_equivalent :
    witnessEncodingScale ~[atTop] (fun β : ℝ => β ^ (1 / 200 : ℝ)) := by
  have hR := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 100)
  have hs : (fun β => Real.sqrt (witnessRadius β)) ~[atTop]
      (fun β : ℝ => β ^ (1 / 200 : ℝ)) := by
    have hR' : witnessRadius ~[atTop] (fun β : ℝ => |β| ^ (1 / 100 : ℝ)) :=
      hR.congr_right (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
        rw [abs_of_pos hβ])
    have h := hR'.rpow (r := (1 / 2 : ℝ)) (by intro β; positivity)
    apply (h.congr_left (Filter.Eventually.of_forall (fun β => by
      simp only [Pi.pow_apply, Real.sqrt_eq_rpow]))).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.pow_apply, abs_of_pos hβ]
    rw [← Real.rpow_mul hβ.le]
    norm_num
  have ht : Tendsto (fun β => Real.sqrt (witnessRadius β)) atTop atTop :=
    hs.symm.tendsto_atTop (tendsto_rpow_atTop (by norm_num))
  exact (isEquivalent_nat_floor.comp_tendsto ht).trans hs

/-- A convenient limit rule for products and quotients of the rounded scales. -/
theorem tendsto_zero_of_equivalent_rpow {f : ℝ → ℝ} {a : ℝ}
    (h : f ~[atTop] (fun β : ℝ => β ^ a)) (ha : a < 0) :
    Tendsto f atTop (𝓝 0) := by
  apply h.symm.tendsto_nhds
  simpa only [neg_neg] using tendsto_rpow_neg_atTop (neg_pos.mpr ha)

/-- Elementary scale ratios used by the entropy and diameter steps, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem witnessScale_ratios :
    Tendsto (fun β => 1 / witnessEncodingScale β ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessEncodingScale β / witnessRadius β) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessLength β / witnessBudget β * witnessEncodingScale β ^ 2)
      atTop (𝓝 0) ∧
    Tendsto (fun β => witnessRadius β ^ 2 / witnessLength β) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessLength β / witnessBudget β) atTop (𝓝 0) ∧
    Tendsto (fun β => witnessLength β / witnessBudget β * witnessRadius β ^ 2)
      atTop (𝓝 0) := by
  have hR := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 100)
  have hL := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 10)
  have hB := witnessPowerScale_equivalent (by norm_num : (0 : ℝ) < 1 / 2)
  have hl := witnessEncodingScale_equivalent
  have one : (fun _ : ℝ => (1 : ℝ)) ~[atTop] (fun _ => (1 : ℝ)) := IsEquivalent.refl
  have convertPower {f : ℝ → ℝ} {a : ℝ} (ha : a < 0)
      (hf : f ~[atTop] (fun β => β ^ a)) : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_equivalent_rpow hf ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply convertPower (a := -(1 / 100)) (by norm_num)
    apply (one.div (hl.pow 2)).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_mul_natCast hβ.le, one_div, ← Real.rpow_neg hβ.le]
    norm_num
  · apply convertPower (a := -(1 / 200)) (by norm_num)
    apply (hl.div hR).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply]
    rw [← Real.rpow_sub hβ]
    norm_num
  · apply convertPower (a := -(39 / 100)) (by norm_num)
    apply ((hL.div hB).mul (hl.pow 2)).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_sub hβ, ← Real.rpow_mul_natCast hβ.le, ← Real.rpow_add hβ]
    norm_num
  · apply convertPower (a := -(8 / 100)) (by norm_num)
    apply ((hR.pow 2).div hL).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_mul_natCast hβ.le, ← Real.rpow_sub hβ]
    norm_num
  · apply convertPower (a := -(4 / 10)) (by norm_num)
    apply (hL.div hB).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.div_apply]
    rw [← Real.rpow_sub hβ]
    norm_num
  · apply convertPower (a := -(38 / 100)) (by norm_num)
    apply ((hL.div hB).mul (hR.pow 2)).congr_right
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    rw [← Real.rpow_sub hβ, ← Real.rpow_mul_natCast hβ.le, ← Real.rpow_add hβ]
    norm_num

end TiltedIsing.Impl.Lozenge
