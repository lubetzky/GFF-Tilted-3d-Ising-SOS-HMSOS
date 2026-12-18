-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.V2.FejerBoxEnergyDefs
public import TiltedIsing.Impl.V2.FejerBoxEnergyKernel
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Integral

public section

noncomputable section

open MeasureTheory Set

namespace TiltedIsing.V2

private def logNear (r x : ℝ) : ℝ :=
  max 0 (Real.log (r / |x|))

private theorem logNear_nonneg (r x : ℝ) : 0 ≤ logNear r x :=
  le_max_left _ _

private theorem logNear_neg (r x : ℝ) : logNear r (-x) = logNear r x := by
  simp [logNear]

private theorem measurable_logNear (r : ℝ) : Measurable (logNear r) := by
  unfold logNear
  fun_prop

private theorem logNear_eq_zero_of_notMem {r : ℝ} (hr : 0 < r) {x : ℝ}
    (hx : x ∉ Ioo (-r) r) : logNear r x = 0 := by
  have h : r ≤ |x| := by
    rw [← not_lt]
    intro habs
    exact hx (abs_lt.mp habs)
  exact max_eq_left (Real.log_nonpos (by positivity) ((div_le_one (hr.trans_le h)).mpr h))

private theorem integrable_logNear {r : ℝ} (hr : 0 < r) :
    Integrable (logNear r) volume := by
  suffices h : IntegrableOn (logNear r) (Ioo (-r) r) volume from
    h.integrable_of_forall_notMem_eq_zero (fun _ ↦ logNear_eq_zero_of_notMem hr)
  have ilog : IntegrableOn Real.log (Ioo (-r) r) volume := by
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith : -r ≤ r)).mp
      (intervalIntegral.intervalIntegrable_log' (a := -r) (b := r))
  have hsum : IntegrableOn (fun x : ℝ ↦ |Real.log r| + |Real.log x|) (Ioo (-r) r) volume :=
    (integrable_const _).add ilog.abs
  apply hsum.mono' (measurable_logNear r).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (logNear_nonneg _ _)]
  by_cases hx : x = 0
  · simp [hx, logNear]
  · unfold logNear
    rw [Real.log_div hr.ne' (abs_ne_zero.mpr hx), Real.log_abs, max_le_iff]
    constructor
    · positivity
    · linarith [le_abs_self (Real.log r), neg_le_abs (Real.log x)]

private theorem integral_logNear {r : ℝ} (hr : 0 < r) :
    (∫ x, logNear r x) = 2 * r := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo (-r) r) (fun _ ↦ logNear_eq_zero_of_notMem hr),
    restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (integrable_logNear hr).intervalIntegrable (integrable_logNear hr).intervalIntegrable]
  have hEven : (∫ x in -r..0, logNear r x) = ∫ x in 0..r, logNear r x := by
    simpa only [logNear_neg, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := logNear r) (a := -r) (b := 0))
  rw [hEven]
  have hHalf : (∫ x in 0..r, logNear r x) = r := by
    calc
      _ = ∫ x in 0..r, Real.log r - Real.log x := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards with x hx
        rw [uIoc_of_le hr.le] at hx
        unfold logNear
        rw [abs_of_pos hx.1, Real.log_div hr.ne' hx.1.ne', max_eq_right]
        exact sub_nonneg.mpr (Real.log_le_log hx.1 hx.2)
      _ = r := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
          intervalIntegral.integral_const, integral_log_from_zero]
        simp [smul_eq_mul]
  rw [hHalf]
  ring

private theorem integrable_logNear_sub {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun x ↦ logNear r (x - a)) volume := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_right volume (-a)).integrable_comp_of_integrable (integrable_logNear hr)

private theorem integral_logNear_sub {r : ℝ} (hr : 0 < r) (a : ℝ) :
    (∫ x, logNear r (x - a)) = 2 * r := by
  rw [← integral_logNear hr]
  simpa only [sub_eq_add_neg] using
    (integral_add_right_eq_self (μ := volume) (logNear r) (-a))

/-- The singular part above the logarithmic level of scale `s` is bounded by two
coordinate tails supported at distances below `1 / s`. -/
private theorem fejerBoxLog_le_split {s : ℝ} (hs : 1 ≤ s) (z : ℝ × ℝ) :
    fejerBoxLog z ≤ 1 + Real.log s + logNear s⁻¹ z.1 + logNear s⁻¹ z.2 := by
  have hs' : 0 < s := zero_lt_one.trans_le hs
  let d := Real.sqrt (z.1 ^ 2 + z.2 ^ 2)
  have hp (x : ℝ) (hx : x ≠ 0) (hxd : |x| ≤ d) :
      Real.log d⁻¹ ≤ Real.log s + logNear s⁻¹ x := by
    have hx' := abs_pos.mpr hx
    rw [Real.log_inv, logNear]
    have hl := Real.log_le_log hx' hxd
    rw [Real.log_div (inv_ne_zero hs'.ne') hx'.ne', Real.log_inv]
    have hm := le_max_right 0 (-Real.log s - Real.log |x|)
    linarith
  have h₁ : |z.1| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.2])
  have h₂ : |z.2| ≤ d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg z.1])
  have hlog := Real.log_nonneg hs
  have hn₁ := logNear_nonneg s⁻¹ z.1
  have hn₂ := logNear_nonneg s⁻¹ z.2
  unfold fejerBoxLog
  change 1 + max 0 (Real.log d⁻¹) ≤ _
  have he : Real.log d⁻¹ ≤ Real.log s + logNear s⁻¹ z.1 + logNear s⁻¹ z.2 := by
    rcases eq_or_ne z.1 0 with hx | hx
    · rcases eq_or_ne z.2 0 with hy | hy
      · have hd : d = 0 := by simp [d, hx, hy]
        rw [hd, inv_zero, Real.log_zero]
        linarith
      · linarith [hp z.2 hy h₂]
    · linarith [hp z.1 hx h₁]
  have hmax := max_le (by positivity : 0 ≤ Real.log s + logNear s⁻¹ z.1 + logNear s⁻¹ z.2) he
  linarith

theorem measurable_fejerBoxLog : Measurable fejerBoxLog := by
  unfold fejerBoxLog
  fun_prop

theorem fejerBoxLog_nonneg (z : ℝ × ℝ) : 0 ≤ fejerBoxLog z :=
  add_nonneg zero_le_one (le_max_left _ _)

theorem measurableSet_fejerBox (ℓ : ℝ) : MeasurableSet (fejerBox ℓ) :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem volume_real_fejerBox {ℓ : ℝ} (hℓ : 0 < ℓ) :
    volume.real (fejerBox ℓ) = ℓ ^ 2 := by
  have hl : ℓ / 2 - -(ℓ / 2) = ℓ := by ring
  rw [measureReal_def, fejerBox, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, hl, ENNReal.toReal_mul, ENNReal.toReal_ofReal hℓ.le,
    pow_two]

private theorem integrable_logNear_restrict {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    Integrable (fun x ↦ logNear r (x - c)) (volume.restrict (Ioo a b)) :=
  (integrable_logNear_sub hr c).mono_measure Measure.restrict_le_self

private theorem integral_logNear_restrict_le {r : ℝ} (hr : 0 < r) (a b c : ℝ) :
    (∫ x in Ioo a b, logNear r (x - c)) ≤ 2 * r := by
  rw [← integral_logNear_sub hr c]
  exact setIntegral_le_integral (integrable_logNear_sub hr c)
    (ae_of_all _ fun _ ↦ logNear_nonneg _ _)

private theorem integrableOn_fejerBoxLog_section (ℓ : ℝ) (u : ℝ × ℝ) :
    IntegrableOn (fun v ↦ fejerBoxLog (v - u)) (fejerBox ℓ) := by
  let ν : Measure ℝ := volume.restrict (Ioo (-(ℓ / 2)) (ℓ / 2))
  have : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have h (c : ℝ) : Integrable (fun x ↦ logNear 1 (x - c)) ν :=
    integrable_logNear_restrict zero_lt_one _ _ _
  unfold IntegrableOn fejerBox
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change Integrable _ (ν.prod ν)
  apply ((integrable_const (1 : ℝ)).add ((h u.1).comp_fst ν) |>.add ((h u.2).comp_snd ν)).mono'
  · exact (measurable_fejerBoxLog.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
  · filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (fejerBoxLog_nonneg _)]
    simpa using fejerBoxLog_le_split (s := 1) le_rfl (v - u)

private theorem integral_fejerBoxLog_section_le {ℓ : ℝ} (hℓ : 0 < ℓ) (u : ℝ × ℝ) :
    (∫ v in fejerBox ℓ, fejerBoxLog (v - u)) ≤ ℓ ^ 2 + 4 * ℓ := by
  let I := Ioo (-(ℓ / 2)) (ℓ / 2)
  let ν : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure ν := by dsimp [ν, I]; infer_instance
  have h (c : ℝ) : Integrable (fun x ↦ logNear 1 (x - c)) ν :=
    integrable_logNear_restrict zero_lt_one _ _ _
  have hvol : (∫ _ in I, (1 : ℝ)) = ℓ := by
    simp only [setIntegral_const, smul_eq_mul, mul_one, I]
    rw [Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hs (v : ℝ × ℝ) : fejerBoxLog (v - u) ≤
      1 + logNear 1 (v.1 - u.1) + logNear 1 (v.2 - u.2) := by
    simpa using fejerBoxLog_le_split (s := 1) le_rfl (v - u)
  calc
    _ ≤ ∫ v in fejerBox ℓ, 1 + logNear 1 (v.1 - u.1) + logNear 1 (v.2 - u.2) := by
      refine integral_mono (integrableOn_fejerBoxLog_section ℓ u) ?_ hs
      unfold fejerBox
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (integrable_const _).add ((h u.1).comp_fst ν) |>.add ((h u.2).comp_snd ν)
    _ = ℓ ^ 2 + (∫ x in I, logNear 1 (x - u.1)) * ℓ +
        ℓ * (∫ x in I, logNear 1 (x - u.2)) := by
      unfold fejerBox
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      change (∫ v, 1 + logNear 1 (v.1 - u.1) + logNear 1 (v.2 - u.2) ∂ν.prod ν) = _
      have h₁ : Integrable (fun v : ℝ × ℝ ↦ logNear 1 (v.1 - u.1)) (ν.prod ν) :=
        (h u.1).comp_fst ν
      have h₂ : Integrable (fun v : ℝ × ℝ ↦ logNear 1 (v.2 - u.2)) (ν.prod ν) :=
        (h u.2).comp_snd ν
      have ha₁ := integral_add' (integrable_const (μ := ν.prod ν) (1 : ℝ)) h₁
      have ha₂ := integral_add' ((integrable_const (1 : ℝ)).add h₁) h₂
      simp only [Pi.add_apply] at ha₁ ha₂
      rw [ha₂, ha₁]
      have hc := integral_prod_mul (μ := ν) (ν := ν) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
      have ha := integral_prod_mul (μ := ν) (ν := ν)
        (fun x ↦ logNear 1 (x - u.1)) (fun _ ↦ (1 : ℝ))
      have hb := integral_prod_mul (μ := ν) (ν := ν)
        (fun _ ↦ (1 : ℝ)) (fun x ↦ logNear 1 (x - u.2))
      simp only [mul_one, one_mul] at hc ha hb
      rw [hc, ha, hb]
      change (∫ _ in I, (1 : ℝ)) * (∫ _ in I, (1 : ℝ)) + _ * (∫ _ in I, (1 : ℝ)) +
        (∫ _ in I, (1 : ℝ)) * _ = _
      rw [hvol, pow_two]
    _ ≤ _ := by
      have h₁ := integral_logNear_restrict_le zero_lt_one (-(ℓ / 2)) (ℓ / 2) u.1
      have h₂ := integral_logNear_restrict_le zero_lt_one (-(ℓ / 2)) (ℓ / 2) u.2
      change (∫ x in I, logNear 1 (x - u.1)) ≤ _ at h₁
      change (∫ x in I, logNear 1 (x - u.2)) ≤ _ at h₂
      nlinarith [mul_le_mul_of_nonneg_right h₁ hℓ.le, mul_le_mul_of_nonneg_left h₂ hℓ.le]

theorem fejerBoxLog_neg (z : ℝ × ℝ) : fejerBoxLog (-z) = fejerBoxLog z := by
  simp [fejerBoxLog]

theorem integrable_fejerBoxLog {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ fejerBoxLog (p.1 - p.2))
      ((volume.restrict (fejerBox ℓ)).prod (volume.restrict (fejerBox ℓ))) := by
  let μ : Measure (ℝ × ℝ) := volume.restrict (fejerBox ℓ)
  have : IsFiniteMeasure μ := by
    unfold μ fejerBox
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    infer_instance
  have h : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ fejerBoxLog (p.1 - p.2)) (μ.prod μ) :=
    (measurable_fejerBoxLog.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
  have hswap (u v : ℝ × ℝ) : fejerBoxLog (u - v) = fejerBoxLog (v - u) := by
    rw [← neg_sub v u, fejerBoxLog_neg]
  apply (integrable_prod_iff h).mpr
  refine ⟨ae_of_all _ (fun u ↦ ?_), ?_⟩
  · simp_rw [hswap u]
    exact integrableOn_fejerBoxLog_section ℓ u
  · apply (integrable_const (ℓ ^ 2 + 4 * ℓ)).mono' h.norm.integral_prod_right'
    filter_upwards with u
    have hnonneg : 0 ≤ ∫ v, fejerBoxLog (v - u) ∂μ :=
      integral_nonneg (fun _ ↦ fejerBoxLog_nonneg _)
    simp only [Real.norm_eq_abs, abs_of_nonneg (fejerBoxLog_nonneg _), hswap u,
      abs_of_nonneg hnonneg]
    exact integral_fejerBoxLog_section_le hℓ u

private theorem integral_fejerBoxKernel_sub {ℓ : ℝ} (hℓ : 0 < ℓ)
    {q : ℕ} (hq : 0 < q) (u : ℝ) :
    (∫ x in Ioo (-(ℓ / 2)) (ℓ / 2), fejerBoxKernel ℓ q (x - u)) = 1 := by
  rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right]
  convert intervalIntegral_fejerBoxKernel hℓ hq (-(ℓ / 2) - u) using 2
  ring

private theorem integral_fejerBoxKernel_logNear_le {ℓ r : ℝ} (hℓ : 0 < ℓ)
    (hr : 0 < r) {q : ℕ} (hq : 0 < q) (u : ℝ) :
    (∫ x in Ioo (-(ℓ / 2)) (ℓ / 2), fejerBoxKernel ℓ q (x - u) * logNear r (x - u)) ≤
      (q / ℓ) * (2 * r) := by
  have h := integrable_logNear_restrict hr (-(ℓ / 2)) (ℓ / 2) u
  calc
    _ ≤ ∫ x in Ioo (-(ℓ / 2)) (ℓ / 2), (q / ℓ) * logNear r (x - u) := by
      refine integral_mono (h.bdd_mul (c := q / ℓ) ?_ ?_) (h.const_mul _) ?_
      · exact ((continuous_fejerBoxKernel ℓ q).comp
          (continuous_id.sub continuous_const)).measurable.aestronglyMeasurable
      · exact ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (fejerBoxKernel_nonneg hℓ q _)]
          exact fejerBoxKernel_le hℓ hq _
      · exact fun x ↦ mul_le_mul_of_nonneg_right (fejerBoxKernel_le hℓ hq _)
          (logNear_nonneg _ _)
    _ ≤ _ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (integral_logNear_restrict_le hr _ _ _) (by positivity)

/-- Integrating the logarithmic majorant against the product Fejér kernel costs
at most the logarithmic level at radius `1 / (N + 1)` plus a constant. -/
theorem integral_fejerBoxKernel_mul_log_le {ℓ : ℝ} (hℓ : 0 < ℓ) (N : ℕ)
    (u : ℝ × ℝ) :
    (∫ v in fejerBox ℓ,
        (fejerBoxKernel ℓ (2 * N + 2) (v.1 - u.1) *
          fejerBoxKernel ℓ (2 * N + 2) (v.2 - u.2)) * fejerBoxLog (v - u)) ≤
      1 + Real.log ((N : ℝ) + 1) + 8 / ℓ := by
  let I := Ioo (-(ℓ / 2)) (ℓ / 2)
  let ν : Measure ℝ := volume.restrict I
  have : IsFiniteMeasure ν := by dsimp [ν, I]; infer_instance
  let q := 2 * N + 2
  let s : ℝ := (N : ℝ) + 1
  let r := s⁻¹
  let L := 1 + Real.log s
  have hs : 1 ≤ s := by
    dsimp [s]
    linarith [Nat.cast_nonneg (α := ℝ) N]
  have hr : 0 < r := by dsimp [r, s]; positivity
  have hq : 0 < q := by dsimp [q]; omega
  let w (c x : ℝ) := fejerBoxKernel ℓ q (x - c)
  have hw (c : ℝ) : Continuous (w c) :=
    (continuous_fejerBoxKernel ℓ q).comp (continuous_id.sub continuous_const)
  have hwn (c x : ℝ) : 0 ≤ w c x := fejerBoxKernel_nonneg hℓ q _
  have hwb (c x : ℝ) : ‖w c x‖ ≤ q / ℓ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hwn c x)]
    exact fejerBoxKernel_le hℓ hq _
  have hwi (c : ℝ) : Integrable (w c) ν :=
    (integrable_const (q / ℓ : ℝ)).mono' (hw c).measurable.aestronglyMeasurable
      (ae_of_all _ (hwb c))
  have hti (c : ℝ) : Integrable (fun x ↦ w c x * logNear r (x - c)) ν :=
    (integrable_logNear_restrict hr _ _ c).bdd_mul (hw c).measurable.aestronglyMeasurable
      (ae_of_all _ (hwb c))
  have hunit (c : ℝ) : ∫ x, w c x ∂ν = 1 := integral_fejerBoxKernel_sub hℓ hq c
  have htail (c : ℝ) : (∫ x, w c x * logNear r (x - c) ∂ν) ≤ (q / ℓ : ℝ) * (2 * r) :=
    integral_fejerBoxKernel_logNear_le hℓ hr hq c
  have hi : Integrable (fun v ↦ fejerBoxLog (v - u)) (ν.prod ν) := by
    have h := integrableOn_fejerBoxLog_section ℓ u
    unfold IntegrableOn fejerBox at h
    rwa [Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  unfold fejerBox
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  change (∫ v, (w u.1 v.1 * w u.2 v.2) * fejerBoxLog (v - u) ∂ν.prod ν) ≤ L + 8 / ℓ
  let A (v : ℝ × ℝ) := L * (w u.1 v.1 * w u.2 v.2)
  let P (v : ℝ × ℝ) := (w u.1 v.1 * logNear r (v.1 - u.1)) * w u.2 v.2
  let Q (v : ℝ × ℝ) := w u.1 v.1 * (w u.2 v.2 * logNear r (v.2 - u.2))
  have hAi : Integrable A (ν.prod ν) := ((hwi u.1).mul_prod (hwi u.2)).const_mul _
  have hPi : Integrable P (ν.prod ν) := (hti u.1).mul_prod (hwi u.2)
  have hQi : Integrable Q (ν.prod ν) := (hwi u.1).mul_prod (hti u.2)
  calc
    _ ≤ ∫ v, A v + P v + Q v ∂ν.prod ν := by
      refine integral_mono (hi.bdd_mul (c := (q / ℓ) * (q / ℓ)) ?_ ?_) ((hAi.add hPi).add hQi) (fun v ↦ ?_)
      · exact (((hw u.1).comp continuous_fst).mul
          ((hw u.2).comp continuous_snd)).measurable.aestronglyMeasurable
      · exact ae_of_all _ fun v ↦ by
          rw [norm_mul]
          exact mul_le_mul (hwb _ _) (hwb _ _) (norm_nonneg _) (by positivity)
      · have hh := mul_le_mul_of_nonneg_left (fejerBoxLog_le_split hs (v - u))
          (mul_nonneg (hwn u.1 v.1) (hwn u.2 v.2))
        convert hh using 1
        simp only [A, P, Q, Prod.fst_sub, Prod.snd_sub, L, r]
        ring
    _ ≤ L + 8 / ℓ := by
      have hAP := integral_add' hAi hPi
      have hAPQ := integral_add' (hAi.add hPi) hQi
      simp only [Pi.add_apply] at hAP hAPQ
      rw [hAPQ, hAP]
      have hp := integral_prod_mul (μ := ν) (ν := ν)
        (fun x ↦ w u.1 x * logNear r (x - u.1)) (w u.2)
      have hq' := integral_prod_mul (μ := ν) (ν := ν)
        (w u.1) (fun x ↦ w u.2 x * logNear r (x - u.2))
      simp only [A, P, Q, integral_const_mul, hp, hq', integral_prod_mul, hunit, mul_one, one_mul]
      have hsum := add_le_add (htail u.1) (htail u.2)
      have hqeq : (q : ℝ) = 2 * s := by simp [q, s]; ring
      have hcancel : (q / ℓ : ℝ) * (2 * r) = 4 / ℓ := by
        rw [hqeq]
        dsimp [r]
        have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
        field_simp
        norm_num
      rw [hcancel] at hsum
      have htotal : 4 / ℓ + 4 / ℓ = 8 / ℓ := by ring
      rw [htotal] at hsum
      linarith

end TiltedIsing.V2
