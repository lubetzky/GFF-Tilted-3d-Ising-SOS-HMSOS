-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessCount

/-!
# Numerical rates for the marked activity and collection bounds

See the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. These helpers prove the scalar
inequalities and limits, keeping their use of coefficient estimates
explicit. They do not replace the activity-sum source node.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open Filter Topology TiltedIsing.Impl.Lozenge
noncomputable section

/-- The damping of the proof of Lemma 4.12 [`lem:marked-union-envelopes`], with B^(-1/2) written as
the reciprocal square root of the nonnegative rounded budget. -/
def markedDamping (ε : ℝ → ℝ) (β : ℝ) : ℝ :=
  4 * ε β + (Real.sqrt (Sos.historyBudget β))⁻¹

/-- The collection exponent displayed at eq. (4.11) [`eq:marked-collection-budget`]. -/
def markedCollectionError (ε a : ℝ → ℝ) (β : ℝ) : ℝ :=
  markedDamping ε β + 2 * a β + ε β +
    Real.log (Sos.historyBudget β) / Sos.historyBudget β

/-- The scalar damping error vanishes whenever the coefficient/shape
rate does; no rate of convergence for ε is required. -/
theorem markedDamping_tendsto_of_rate {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) : Tendsto (markedDamping ε) atTop (𝓝 0) := by
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    have heq : Sos.historyBudget = witnessBudget := by
      funext β
      unfold Sos.historyBudget witnessBudget witnessPowerScale
      rw [Real.sqrt_eq_rpow]
    rw [heq]
    exact witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have hroot := Real.tendsto_sqrt_atTop.comp hB
  have hi := tendsto_inv_atTop_zero.comp hroot
  change Tendsto (fun β => 4 * ε β + (Real.sqrt (Sos.historyBudget β))⁻¹) atTop (𝓝 0)
  simpa only [Function.comp_def, mul_zero, add_zero] using (hε.const_mul 4).add hi

/-- The complete scalar collection exponent tends to zero once the
activity sum and shape rates do (eq. (4.11) [`eq:marked-collection-budget`]). -/
theorem markedCollectionError_tendsto_of_rates {ε a : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 0)) :
    Tendsto (markedCollectionError ε a) atTop (𝓝 0) := by
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    convert witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext β
    unfold Sos.historyBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have hlog : Tendsto (fun β => Real.log (Sos.historyBudget β) / Sos.historyBudget β) atTop (𝓝 0) := by
    have hh := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hB
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using hh
  change Tendsto (fun β => markedDamping ε β + 2 * a β + ε β +
    Real.log (Sos.historyBudget β) / Sos.historyBudget β) atTop (𝓝 0)
  simpa only [mul_zero, add_zero] using
    (((markedDamping_tendsto_of_rate hε).add (ha.const_mul 2)).add hε).add hlog

/-- A reciprocal-square-root lower bound on the damping pays its small
denominator, exactly as in the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedDamping_tail_bound_of_nonneg (B ε : ℝ) (hB : 0 < B) (hε : 0 ≤ ε) :
    let ζ := 4 * ε + (Real.sqrt B)⁻¹
    ζ⁻¹ * Real.exp (-ζ * B / 2) ≤ Real.sqrt B * Real.exp (-Real.sqrt B / 2) := by
  dsimp
  let ζ := 4 * ε + (Real.sqrt B)⁻¹
  have hs : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hζ : (Real.sqrt B)⁻¹ ≤ ζ := by dsimp [ζ]; linarith
  have hζp : 0 < ζ := (inv_pos.mpr hs).trans_le hζ
  have hsζ : 1 ≤ Real.sqrt B * ζ := by
    have hh := mul_le_mul_of_nonneg_left hζ hs.le
    simpa only [mul_inv_cancel₀ hs.ne'] using hh
  have hi : ζ⁻¹ ≤ Real.sqrt B := by
    rw [inv_eq_one_div, div_le_iff₀ hζp]
    exact hsζ
  have hζB : Real.sqrt B ≤ ζ * B := by
    have hh := mul_le_mul_of_nonneg_right hsζ hs.le
    calc
      Real.sqrt B = 1 * Real.sqrt B := by ring
      _ ≤ Real.sqrt B * ζ * Real.sqrt B := hh
      _ = ζ * B := by nlinarith [Real.sq_sqrt hB.le]
  apply mul_le_mul hi (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) hs.le

/-- The scalar majorant in the activity-sum proof tends to zero at
the rounded history scales, the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
theorem markedActivityMajorant_tendsto (C c : ℝ) (hc : 0 < c) :
    Tendsto (fun β : ℝ => C * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
      C * Real.sqrt (Sos.historyBudget β) *
        Real.exp (-Real.sqrt (Sos.historyBudget β) / 2)) atTop (𝓝 0) := by
  have hpower : Tendsto (fun β : ℝ => c * β ^ (2 / 5 : ℝ) / 3) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).const_mul_atTop hc).atTop_div_const (by norm_num)
  have hthin := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hpower).const_mul C
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    convert witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext β
    unfold Sos.historyBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  have htail := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1 / 2)
    (by norm_num)).comp (Real.tendsto_sqrt_atTop.comp hB)
  have htail' : Tendsto (fun β => C * Real.sqrt (Sos.historyBudget β) *
      Real.exp (-Real.sqrt (Sos.historyBudget β) / 2)) atTop (𝓝 0) := by
    convert htail.const_mul C using 1 <;> simp [Function.comp_def, mul_assoc, neg_div, div_eq_mul_inv, mul_comm, mul_left_comm]
  simpa only [Function.comp_def, neg_div, mul_zero, add_zero] using hthin.add htail'

/-- Extracting the thin enhancement gives the claimed β^(3/10)
exponent once the scalar collection rate tends to zero, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
This is a conditional numerical helper, not a merged coefficient bound. -/
theorem markedThinExponent_of_errorLimit {e : ℝ → ℝ} {c : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hc : 0 < c) :
    ∀ᶠ β : ℝ in atTop,
      e β - (c * β ^ (2 / 5 : ℝ)) * Sos.historyThinThreshold β / 2 ≤
        -(c / 4) * β ^ (3 / 10 : ℝ) := by
  have hp := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 10)).const_mul_atTop
    (div_pos hc (by norm_num) : 0 < c / 4)
  filter_upwards [he.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1)),
    hp.eventually (eventually_ge_atTop 1), eventually_gt_atTop (0 : ℝ)] with β he hp hβ
  have hmul : β ^ (2 / 5 : ℝ) * Sos.historyThinThreshold β = β ^ (3 / 10 : ℝ) := by
    unfold Sos.historyThinThreshold
    rw [← Real.rpow_add hβ]
    norm_num
  have hh : (c * β ^ (2 / 5 : ℝ)) * Sos.historyThinThreshold β = c * β ^ (3 / 10 : ℝ) := by
    rw [mul_assoc, hmul]
  rw [hh]
  nlinarith

/-- The last squeeze in the activity-sum argument, the proof of Lemma 4.12 [`lem:marked-union-envelopes`].
The majorant premise is explicitly a dependency to prove for the actual
coefficient activities; this helper is not the activity-sum source node. -/
theorem markedActivity_tendsto_of_majorant {a ε : ℝ → ℝ} {C c : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c)
    (hε : ∀ᶠ β : ℝ in atTop, 0 ≤ ε β)
    (ha : ∀ᶠ β : ℝ in atTop, 0 ≤ a β ∧
      a β ≤ C * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
        C * (markedDamping ε β)⁻¹ *
          Real.exp (-markedDamping ε β * Sos.historyBudget β / 2)) :
    Tendsto a atTop (𝓝 0) := by
  have hB : Tendsto Sos.historyBudget atTop atTop := by
    convert witnessPowerScale_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 1
    funext β
    unfold Sos.historyBudget witnessPowerScale
    rw [Real.sqrt_eq_rpow]
  apply squeeze_zero' (ha.mono fun _ h => h.1) _ (markedActivityMajorant_tendsto C c hc)
  filter_upwards [ha, hε, hB.eventually (eventually_gt_atTop 0)] with β ha hε hB
  apply ha.2.trans
  have hh := mul_le_mul_of_nonneg_left (markedDamping_tail_bound_of_nonneg
    (Sos.historyBudget β) (ε β) hB hε) hC
  unfold markedDamping
  calc
    _ = C * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
        C * ((4 * ε β + (Real.sqrt (Sos.historyBudget β))⁻¹)⁻¹ *
          Real.exp (-(4 * ε β + (Real.sqrt (Sos.historyBudget β))⁻¹) * Sos.historyBudget β / 2)) := by ring
    _ ≤ C * Real.exp (-(c * β ^ (2 / 5 : ℝ)) / 3) +
        C * (Real.sqrt (Sos.historyBudget β) * Real.exp (-Real.sqrt (Sos.historyBudget β) / 2)) :=
      add_le_add le_rfl hh
    _ = _ := by ring

end
end TiltedIsing.Impl.RG
