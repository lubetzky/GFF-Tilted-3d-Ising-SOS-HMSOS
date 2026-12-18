-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerWeightedDefect
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementScale
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic

/-! # Measurability of nearest-image sampler rows -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG MeasureTheory

/-- The coordinatewise nearest-period choice is measurable, including its seams. -/
theorem measurable_nearestTaylorPeriod (L : ℝ) : Measurable (nearestTaylorPeriod L) := by
  have hr : Measurable (round : ℝ → ℤ) := by
    have hf : Measurable (fun x : ℝ => ⌊2 * x⌋) :=
      Int.measurable_floor.comp (measurable_const.mul measurable_id)
    have hg : Measurable (fun z : ℤ => (z + 1) / 2) := measurable_of_countable _
    convert hg.comp hf using 1
    funext x
    exact round_eq_div x
  exact (hr.comp (measurable_fst.div_const L)).prodMk
    (hr.comp (measurable_snd.div_const L))

/-- The nearest displacement is a measurable function even at a seam. -/
theorem measurable_nearestTaylorDisplacement (L : ℝ) :
    Measurable (nearestTaylorDisplacement L) := by
  have h := measurable_nearestTaylorPeriod L
  have hc : Measurable (fun z : ℤ => (z : ℝ)) := measurable_of_countable _
  unfold nearestTaylorDisplacement
  exact measurable_id.sub ((measurable_const.mul (hc.comp h.fst)).prodMk
    (measurable_const.mul (hc.comp h.snd)))

/-- The signed planar image at the nearest antiperiodic lift. -/
noncomputable def signedTaylorPlanarSampler (L : ℝ) (m : ℝ × ℝ → ℂ)
    (q : ℝ × ℝ) : ℂ :=
  imageSign (nearestTaylorPeriod L q) *
    shellInverseFourierInterpolation m (nearestTaylorDisplacement L q)

/-- The signed image remains measurable at the boundaries between lift cells. -/
theorem measurable_signedTaylorPlanarSampler (L : ℝ) {m : ℝ × ℝ → ℂ}
    (hm : Continuous m) (hi : HasCompactSupport m) :
    Measurable (signedTaylorPlanarSampler L m) := by
  have hs : Measurable (imageSign : ℤ × ℤ → ℂ) := measurable_of_countable _
  unfold signedTaylorPlanarSampler
  exact (hs.comp (measurable_nearestTaylorPeriod L)).mul
    ((continuous_shellInverseFourierInterpolation hm hi).measurable.comp
      (measurable_nearestTaylorDisplacement L))

/-- A bounded signed image has an integrable Peano segment even when the
segment crosses nearest-lift seams. -/
theorem intervalIntegrable_signedTaylorPlanarSampler (L : ℝ) {m : ℝ × ℝ → ℂ}
    (hm : Continuous m) (hi : HasCompactSupport m) {C : ℝ}
    (hC : ∀ q, ‖shellInverseFourierInterpolation m q‖ ≤ C)
    (R : TaylorReplacement) (x d : ℝ × ℝ) :
    IntervalIntegrable (fun τ : ℝ => R.peanoWeight τ *
      signedTaylorPlanarSampler L m (x + τ • d)) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  apply MeasureTheory.IntegrableOn.of_bound (by simp)
    ((R.continuous_peanoWeight.measurable.mul
      ((measurable_signedTaylorPlanarSampler L hm hi).comp
        (continuous_const.add (continuous_id.smul continuous_const)).measurable)).aestronglyMeasurable)
    C
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with τ hτ
  change ‖R.peanoWeight τ * signedTaylorPlanarSampler L m (x + τ • d)‖ ≤ C
  rw [norm_mul]
  have hw := R.norm_peanoWeight_le τ ⟨hτ.1.le, hτ.2⟩
  have hb : ‖signedTaylorPlanarSampler L m (x + τ • d)‖ ≤ C := by
    unfold signedTaylorPlanarSampler
    rw [norm_mul, norm_imageSign, one_mul]
    exact hC _
  exact (mul_le_of_le_one_left (norm_nonneg _) hw).trans hb

/-- The auxiliary Gevrey sampler has compact support. -/
theorem hasCompactSupport_taylorSamplingProfile (c0 : ℝ) (hc : 0 < c0) :
    HasCompactSupport (taylorSamplingProfile c0) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) c0)
    (fun q hq => by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra! h
      exact hq (taylorSamplingProfile_eq_zero c0 hc (h.le.trans (norm_le_planeNorm q))))

/-- For the actual Taylor sampler every signed nearest-image Peano segment
is integrable, including segments crossing seams. -/
theorem TaylorReplacement.intervalIntegrable_signedSampler (c0 : ℝ) (hc : 0 < c0)
    (R : TaylorReplacement) (L : ℝ) (x d : ℝ × ℝ) :
    IntervalIntegrable (fun τ : ℝ => R.peanoWeight τ *
      signedTaylorPlanarSampler L (taylorSamplingProfile c0) (x + τ • d)) volume 0 1 := by
  obtain ⟨C, b, hC, hb, hdec⟩ := taylorSamplingProfile_planar_decay c0 hc
  apply intervalIntegrable_signedTaylorPlanarSampler L
    (taylorSamplingProfile_gevrey c0 hc).1.continuous
    (hasCompactSupport_taylorSamplingProfile c0 hc) (C := C) _ R x d
  intro q
  calc
    _ ≤ C * Real.exp (-b * Real.sqrt ‖q‖) := hdec q
    _ ≤ C := by
      have h : Real.exp (-b * Real.sqrt ‖q‖) ≤ 1 := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb.le) (Real.sqrt_nonneg _)
      nlinarith

end TiltedIsing.Impl.Reference.GMT20Parameters
