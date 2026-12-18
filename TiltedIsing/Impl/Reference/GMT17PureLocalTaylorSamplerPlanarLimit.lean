-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerPointwise
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAverageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalStretchImageRows
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniformTorus
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorGevreySampler
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingDecay
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplingTransport
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! # Planar limits of the sampler rows used by the Taylor remainder

After dividing out the rescaled grid cell area, the moving sample
line is the scale-one torus Fourier kernel. Its Peano average has
the corresponding planar limit, including the integration along
the moving Taylor segment.
-/

public section

open Filter Topology MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

/-- Separate the exact cell area before taking the sample row limit. -/
theorem fourierProbeRow_taylorTrimCutoff_eq_scaleOne
    (c0 : ℝ) (hc : 0 < c0) {L : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (k : ℕ) (plus : Bool) (x : ℝ × ℝ) (j : Fin N × Fin N) :
    let d := if plus then x - samplePoint L N j else samplePoint L N j - x
    let a : ℝ := 2^k
    fourierProbeRow c0 L N plus (fun n =>
      taylorTrimCutoff c0 k (adaptedMode L n) * signedProbePhase plus (adaptedMode L n) x) j =
      (((L/a/N)^2 : ℝ) : ℂ) *
        torusProbeKernel c0 (L/a) (taylorSamplingProfile c0) (a⁻¹ • d) := by
  intro d a
  rw [fourierProbeRow_translated_eq_torusProbeKernel c0 hL.ne' hN plus (taylorTrimCutoff c0 k) x j]
  change (((L/N)^2 : ℝ) : ℂ) *
    torusProbeKernel c0 L (fun q => taylorSamplingProfile c0 ((2 : ℝ)^k • q)) d = _
  rw [torusProbeKernel_scale c0 hc hL k _ (fun _ hx => taylorSamplingProfile_eq_zero c0 hc hx),
    ← mul_assoc, ← Complex.ofReal_mul]
  apply congrArg (fun v : ℝ => (v : ℂ) *
    torusProbeKernel c0 (L/a) (taylorSamplingProfile c0) (a⁻¹ • d))
  dsimp only [a]
  ring

private theorem continuous_torusProbeKernel_fixed (c0 L : ℝ) (m : ℝ × ℝ → ℂ) :
    Continuous (torusProbeKernel c0 L m) := by
  unfold torusProbeKernel momentumPairing
  fun_prop

/-- The averaged smooth sampling row converges with a moving
displacement at every interpolation point. This includes both
Peano weights in the first and second Taylor differences. -/
theorem tendsto_taylorSamplingProfile_segmentIntegral
    (c0 : ℝ) (hc : 0 < c0) (w : ℝ → ℂ) (hw : Continuous w)
    {B : ℝ} (hB : 0 ≤ B) (hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖w t‖ ≤ B)
    {x d : ℝ → ℝ × ℝ} {x₀ d₀ : ℝ × ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hd : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun L => ∫ t : ℝ in 0..1, w t *
      torusProbeKernel c0 L (taylorSamplingProfile c0) (x L + t • d L))
      atTop (𝓝 (∫ t : ℝ in 0..1, w t *
        shellInverseFourierInterpolation (taylorSamplingProfile c0) (x₀ + t • d₀))) := by
  obtain ⟨C,b,hC,hb,hdec⟩ := taylorSamplingProfile_planar_decay c0 hc
  let m := taylorSamplingProfile c0
  have hs : ContDiff ℝ ∞ m := (taylorSamplingProfile_gevrey c0 hc).1
  have hm (q : ℝ × ℝ) (hq : c0 ≤ planeNorm q) : m q = 0 :=
    taylorSamplingProfile_eq_zero c0 hc hq
  obtain ⟨A,hA,hrow⟩ := norm_torusProbeKernel_sqrtWeight_le_of_decay c0 hc m hs hm hC.le hb.le hdec
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  letI : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  simp only [intervalIntegral.integral_of_le zero_le_one]
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (fun _ : ℝ => B*(A*(4*4))) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun L =>
      (hw.mul ((continuous_torusProbeKernel_fixed c0 L m).comp
        (continuous_const.add (continuous_id.smul continuous_const)))).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with L hL
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Eventually.of_forall fun t ht => ?_
    let y := x L + t • d L
    have h := hrow (zero_lt_one.trans_le hL) y
    have hE : 1 ≤ Real.exp (b / 2 * Real.sqrt (quotientRadius L y)) :=
      Real.one_le_exp (by positivity)
    have ht' : ‖torusProbeKernel c0 L m y‖ ≤ A*(4*4) := by
      calc
        _ ≤ ‖torusProbeKernel c0 L m y‖ * Real.exp (b / 2 * Real.sqrt (quotientRadius L y)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hE (norm_nonneg (torusProbeKernel c0 L m y))
        _ ≤ _ := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul (imageRow_le_four hL _)
          (imageRow_le_four hL _) (imageRow_nonneg _ _) (by norm_num)) hA)
    rw [norm_mul]
    exact mul_le_mul (hbound t ht) ht' (norm_nonneg _) hB
  · exact Eventually.of_forall fun t =>
      (tendsto_torusProbeKernel_atTop c0 hc m hs hm (hx.add
        ((tendsto_const_nhds (x := t)).smul hd))).const_mul _

/-- The Peano sampler has the same inverse-square finite-period
defect as its constituent lines when the segment stays in the
half-period box. -/
theorem norm_taylorSamplingProfile_segmentDefect_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℝ}, 0 < L → ∀ (x d : ℝ × ℝ) (w : ℝ → ℂ) {B : ℝ},
      0 ≤ B → (∀ t ∈ Set.Ioc (0 : ℝ) 1, ‖w t‖ ≤ B) →
      (∀ t ∈ Set.Ioc (0 : ℝ) 1, |(x + t • d).1| ≤ L/2 ∧ |(x + t • d).2| ≤ L/2) →
      ‖∫ t : ℝ in 0..1, w t * (torusProbeKernel c0 L (taylorSamplingProfile c0) (x + t • d) -
        shellInverseFourierInterpolation (taylorSamplingProfile c0) (x + t • d))‖ ≤
        B*C*(32/L^2*(1+16/L^2)) := by
  obtain ⟨C,hC,hrow⟩ := norm_torusProbeKernel_sub_planar_le c0 hc (taylorSamplingProfile c0)
    (taylorSamplingProfile_gevrey c0 hc).1 (fun _ hq => taylorSamplingProfile_eq_zero c0 hc hq)
  refine ⟨C,hC,?_⟩
  intro L hL x d w B hB hw hseg
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => w t *
      (torusProbeKernel c0 L (taylorSamplingProfile c0) (x + t • d) -
        shellInverseFourierInterpolation (taylorSamplingProfile c0) (x + t • d)))
    (C := B*(C*(32/L^2*(1+16/L^2)))) (by
      intro t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul (hw t ht) (hrow L hL _ (hseg t ht).1 (hseg t ht).2) (norm_nonneg _) hB)
  simpa only [sub_zero, abs_one, mul_one, mul_assoc] using h

end TiltedIsing.Impl.Reference.GMT20Parameters
