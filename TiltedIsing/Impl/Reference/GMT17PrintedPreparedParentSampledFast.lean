-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartSampler
public import TiltedIsing.Impl.Reference.GMT17NativeChartPacketFourier
import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import Mathlib.Tactic

/-! # The fast pairing on the sampled child fields -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG MeasureTheory
open scoped InnerProductSpace

private theorem cellMultiplier_continuous (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (ω : Fin 2) :
    Continuous (chartCellMultiplier j z ω) := by
  have hz' : 1 + z ≠ 0 := by
    intro h
    have he : z = -1 := by linear_combination h
    simp [he] at hz
  have he : chartCellMultiplier j z ω = fun q => chartOldUnitMultiplier j z ω q * (1 + z) := by
    funext q
    simp only [chartOldUnitMultiplier, mul_assoc, inv_mul_cancel₀ hz', mul_one]
  rw [he]
  exact (chartOldUnitMultiplier_contDiff j hz ω).continuous.mul continuous_const

private noncomputable def fastLow (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (ω : Fin 2) (α : Fin 4) :
    JetLowFunction (chartCellSamplingRadius D j) α :=
  jetKernelOneStepDensityLow _ α (jetShellInverseDensity 1 (chartCellMultiplier j z ω))
    (by
      unfold jetShellInverseDensity
      exact continuous_const.mul ((cellMultiplier_continuous j z hz ω).comp (by fun_prop)))
    (by
      intro q hq
      rw [← jetKernelOneStep_momentumNorm]
      refine chartCellMultiplier_inner_on_plateau D hj z ω ?_
      intro he
      exact hq (by simp [jetShellInverseDensity, he]))

private theorem fastLow_value (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (ω : Fin 2) (α : Fin 4) (x : ℂ) :
    (fastLow D j hj z hz ω α).value x = chartOrientedFourierLine j z ω
      (jetLabelSign α * x.re, jetLabelSign α * x.im) := by
  rw [fastLow, jetKernelOneStepDensityLow_value]
  let f (q : ℝ × ℝ) := Complex.exp (((q.1 * (jetLabelSign α * x.re) +
    q.2 * (jetLabelSign α * x.im) : ℝ) : ℂ) * Complex.I) *
    chartCellMultiplier j z ω q
  have he (q : ℂ) : Complex.exp (Complex.I * (↑(jetLabelSign α * inner ℝ q x) : ℂ)) *
      jetShellInverseDensity 1 (chartCellMultiplier j z ω) q =
      ((2 * (Real.pi : ℂ)) ^ 2)⁻¹ * f (q.re, q.im) := by
    unfold jetShellInverseDensity f
    have hphase : (jetLabelSign α * inner ℝ q x : ℝ) =
        q.re * (jetLabelSign α * x.re) + q.im * (jetLabelSign α * x.im) := by
      simp [Complex.mul_re]
      ring
    rw [hphase, mul_comm Complex.I]
    push_cast
    ring
  simp_rw [he, integral_const_mul]
  have hf := Complex.volume_preserving_equiv_real_prod.integral_comp' f
  change (∫ q : ℂ, f (q.re, q.im)) = ∫ q : ℝ × ℝ, f q at hf
  rw [hf]
  rfl

/-- The displacement stencil used at each original occurrence. It is the
same interpolation row whether that occurrence is retained or contracted. -/
@[expose] noncomputable def preparedParentCellSample (d : ℝ) (x : ℂ) (u : Fin 2 → ℤ) : ℂ :=
  shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
    ((x.re, x.im) - ((u 0 : ℝ), (u 1 : ℝ)))

/-- Each fractional cell site contributes an absolutely summable row. -/
theorem preparedParentCellSample_hasSum {d : ℝ} (hd : 0 < d) (hπ : 2 * d < Real.pi) (x : ℂ) :
    HasSum (preparedParentCellSample d x) 1 := by
  let φ := JetLowFunction.planeWave d 0 0 (by simpa using hd.le)
  have hφ (y : ℂ) : φ.value y = 1 := by
    simp [φ, JetLowFunction.planeWave_value]
  unfold preparedParentCellSample
  simpa only [JetLowFunction.jet_zero, hφ, mul_one] using
    φ.jet_sampling_circularRadius hd le_rfl hπ JetMultiIndex.zero x

private theorem fastLine_bound (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (ω : Fin 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ × ℝ, ‖chartOrientedFourierLine j z ω r‖ ≤ B := by
  let φ := fastLow D j hj z hz ω 0
  refine ⟨∫ q, ‖φ.density q‖ ∂φ.spectralMeasure,
    integral_nonneg (fun _ => norm_nonneg _), fun r => ?_⟩
  have h := φ.norm_value_le (⟨r.1, r.2⟩ : ℂ)
  simpa [φ, fastLow_value, jetLabelSign] using h

/-- Both ends of a real-coordinate fast line can be sampled jointly.
The white end uses the negative Fourier sign, with the oriented
black–white entry kept intact throughout the two sums. -/
theorem preparedParentOrientedFast_hasSum (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j)
    (z : ℂ) (hz : ‖z‖ < 1) (ω : Fin 2) (x y : ℂ) :
    let d := chartCellSamplingRadius D j
    let u (a : Fin 2 → ℤ) : ℝ × ℝ := (a 0, a 1)
    HasSum (fun a : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      preparedParentCellSample d x a.1 * preparedParentCellSample d y a.2 *
        chartOrientedFourierLine j z ω (u a.1 - u a.2))
      (chartOrientedFourierLine j z ω ((x.re, x.im) - (y.re, y.im))) := by
  intro d u
  let K := chartOrientedFourierLine j z ω
  let lx := preparedParentCellSample d x
  let ly := preparedParentCellSample d y
  have hd : 0 < d := chartCellSamplingRadius_pos D j
  have hπ : 2 * d < Real.pi := by dsimp only [d]; linarith [chartCellSamplingRadius_lt D j]
  let X := fastLow D j hj z hz ω 0
  let Y := fastLow D j hj z hz ω 1
  have hX (t : ℂ) : X.value t = K (t.re, t.im) := by
    simp [X, K, fastLow_value, jetLabelSign]
  have hY (t : ℂ) : Y.value t = K (-t.re, -t.im) := by
    simp [Y, K, fastLow_value, jetLabelSign]
  have hleft (t : ℂ) : HasSum (fun a => lx a * K (u a - (t.re, t.im)))
      (K ((x.re, x.im) - (t.re, t.im))) := by
    dsimp only [lx, u, preparedParentCellSample, Prod.mk_sub_mk]
    simpa only [jetKernelOneStepTranslateLow_value, JetLowFunction.jet_zero, hX,
      Complex.sub_re, Complex.sub_im, Prod.mk_sub_mk] using
      (jetKernelOneStepTranslateLow X t).jet_sampling_circularRadius hd le_rfl hπ JetMultiIndex.zero x
  have hright (t : ℂ) : HasSum (fun a => ly a * K ((t.re, t.im) - u a))
      (K ((t.re, t.im) - (y.re, y.im))) := by
    dsimp only [ly, u, preparedParentCellSample, Prod.mk_sub_mk]
    simpa only [jetKernelOneStepTranslateLow_value, JetLowFunction.jet_zero, hY,
      Complex.sub_re, Complex.sub_im, neg_sub, Prod.mk_sub_mk] using
      (jetKernelOneStepTranslateLow Y t).jet_sampling_circularRadius hd le_rfl hπ JetMultiIndex.zero y
  obtain ⟨B, hB, hb⟩ := fastLine_bound D j hj z hz ω
  let F (a : (Fin 2 → ℤ) × (Fin 2 → ℤ)) := lx a.1 * ly a.2 * K (u a.1 - u a.2)
  have hm : Summable (fun a : (Fin 2 → ℤ) × (Fin 2 → ℤ) => ‖lx a.1‖ * ‖ly a.2‖) :=
    (preparedParentCellSample_hasSum hd hπ x).summable.norm.mul_of_nonneg
      (preparedParentCellSample_hasSum hd hπ y).summable.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hs : Summable F := by
    apply Summable.of_norm
    refine (hm.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro a
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
  have hrow (a : Fin 2 → ℤ) :
      HasSum (fun b => F (a, b)) (lx a * K (u a - (y.re, y.im))) := by
    refine ((hright (⟨(a 0 : ℝ), (a 1 : ℝ)⟩ : ℂ)).mul_left (lx a)).congr_fun ?_
    intro b
    change (lx a * ly b) * K (u a - u b) = _
    exact mul_assoc _ _ _
  have hout : HasSum (fun a => lx a * K (u a - (y.re, y.im))) _ := hleft y
  have he := (hs.hasSum.prod_fiberwise hrow).unique hout
  change HasSum F (K ((x.re, x.im) - (y.re, y.im)))
  exact he ▸ hs.hasSum

end TiltedIsing.Impl.Reference.GMT17Printed
