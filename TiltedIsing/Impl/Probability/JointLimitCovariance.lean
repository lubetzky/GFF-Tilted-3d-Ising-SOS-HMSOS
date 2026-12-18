-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Probability.JointLimitCore

/-! Bounded integral and covariance estimates for the proof of Lemma 6.7 [`lem:joint-limit`]. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace TiltedIsing.Impl

private theorem product_bound {Ω : Type*} (f g : Ω → ℝ) {c d : ℝ}
    (hc : 0 ≤ c) (hf : ∀ p, |f p| ≤ c) (hg : ∀ p, |g p| ≤ d) :
    ∀ p, |f p * g p| ≤ c * d := by
  intro p
  rw [abs_mul]
  exact mul_le_mul (hf p) (hg p) (abs_nonneg _) hc

/-- Difference of products bounded by the two individual errors. -/
theorem jointLimit_product_error (u v u' v' c d : ℝ)
    (hu' : |u'| ≤ c) (hv : |v| ≤ d) :
    |u * v - u' * v'| ≤ d * |u - u'| + c * |v - v'| := by
  calc
    _ = |(u - u') * v + u' * (v - v')| := by congr 1; ring
    _ ≤ |(u - u') * v| + |u' * (v - v')| := abs_add_le _ _
    _ ≤ d * |u - u'| + c * |v - v'| := by
      simp only [abs_mul]
      exact add_le_add (by nlinarith [abs_nonneg (u-u')])
        (by nlinarith [abs_nonneg (v-v')])

/-- Changing both bounded observables changes covariance by at most twice the
sum of their mean absolute errors, weighted by the other observable's bound. -/
theorem jointLimit_covariance_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (u v u' v' : Ω → ℝ)
    (hmu : Measurable u) (hmv : Measurable v) (hmu' : Measurable u') (hmv' : Measurable v')
    {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hu : ∀ p, |u p| ≤ c) (hv : ∀ p, |v p| ≤ d)
    (hu' : ∀ p, |u' p| ≤ c) (hv' : ∀ p, |v' p| ≤ d) :
    |jointLimitCovariance μ u v - jointLimitCovariance μ u' v'| ≤
      2 * d * (∫ p, |u p - u' p| ∂μ) + 2 * c * (∫ p, |v p - v' p| ∂μ) := by
  have hiu := jointLimit_bounded_integrable μ u hmu c hu
  have hiv := jointLimit_bounded_integrable μ v hmv d hv
  have hiu' := jointLimit_bounded_integrable μ u' hmu' c hu'
  have hiv' := jointLimit_bounded_integrable μ v' hmv' d hv'
  have hip := jointLimit_bounded_integrable μ _ (hmu.mul hmv) (c*d) (product_bound u v hc hu hv)
  have hip' := jointLimit_bounded_integrable μ _ (hmu'.mul hmv') (c*d) (product_bound u' v' hc hu' hv')
  change Integrable (fun p => u p*v p) μ at hip
  change Integrable (fun p => u' p*v' p) μ at hip'
  have heu : |(∫ p, u p ∂μ) - ∫ p, u' p ∂μ| ≤ ∫ p, |u p-u' p| ∂μ := by
    rw [← integral_sub hiu hiu']
    exact abs_integral_le_integral_abs
  have hev : |(∫ p, v p ∂μ) - ∫ p, v' p ∂μ| ≤ ∫ p, |v p-v' p| ∂μ := by
    rw [← integral_sub hiv hiv']
    exact abs_integral_le_integral_abs
  have hep : |(∫ p, u p*v p ∂μ) - ∫ p, u' p*v' p ∂μ| ≤
      d * (∫ p, |u p-u' p| ∂μ) + c * (∫ p, |v p-v' p| ∂μ) := by
    rw [← integral_sub hip hip']
    calc
      _ ≤ ∫ p, |u p*v p-u' p*v' p| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ p, d*|u p-u' p|+c*|v p-v' p| ∂μ :=
        integral_mono (hip.sub hip').abs
          (((hiu.sub hiu').abs.const_mul d).add ((hiv.sub hiv').abs.const_mul c))
          (fun p => jointLimit_product_error _ _ _ _ _ _ (hu' p) (hv p))
      _ = _ := by
        have hdu : Integrable (fun p => d*|u p-u' p|) μ := (hiu.sub hiu').abs.const_mul d
        have hcv : Integrable (fun p => c*|v p-v' p|) μ := (hiv.sub hiv').abs.const_mul c
        rw [integral_add hdu hcv, integral_const_mul, integral_const_mul]
  have hem : |(∫ p, u p ∂μ)*(∫ p, v p ∂μ) -
      (∫ p, u' p ∂μ)*(∫ p, v' p ∂μ)| ≤
      d * (∫ p, |u p-u' p| ∂μ) + c * (∫ p, |v p-v' p| ∂μ) :=
    (jointLimit_product_error _ _ _ _ _ _ (jointLimit_integral_bound μ u' c hu')
      (jointLimit_integral_bound μ v d hv)).trans
      (add_le_add (mul_le_mul_of_nonneg_left heu hd) (mul_le_mul_of_nonneg_left hev hc))
  unfold jointLimitCovariance
  calc
    _ = |((∫ p, u p*v p ∂μ)-(∫ p, u' p*v' p ∂μ)) -
      ((∫ p, u p ∂μ)*(∫ p, v p ∂μ)-(∫ p, u' p ∂μ)*(∫ p, v' p ∂μ))| := by congr 1; ring
    _ ≤ _ := (abs_sub _ _).trans (by linarith)

/-- Weighted law of total covariance for a Markov disintegration. The weights are
base observables; the two surface functions are independent of the base parameter. -/
theorem jointLimit_weighted_totalCovariance {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : Kernel α β) [IsMarkovKernel K]
    (a b : α → ℝ) (f h : β → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) (hh : Measurable h)
    {ca cb cf ch : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hcf : 0 ≤ cf) (_hch : 0 ≤ ch)
    (hba : ∀ p, |a p| ≤ ca) (hbb : ∀ p, |b p| ≤ cb)
    (hbf : ∀ p, |f p| ≤ cf) (hbh : ∀ p, |h p| ≤ ch) :
    jointLimitCovariance (μ ⊗ₘ K) (fun p => a p.1 * f p.2) (fun p => b p.1 * h p.2) =
      (∫ s, a s * b s * jointLimitCovariance (K s) f h ∂μ) +
      jointLimitCovariance μ (fun s => a s * ∫ t, f t ∂K s)
        (fun s => b s * ∫ t, h t ∂K s) := by
  have hm (v : β → ℝ) (hv : Measurable v) :
      Measurable (fun s => ∫ t, v t ∂K s) :=
    (hv.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hmf s : |∫ t, f t ∂K s| ≤ cf := jointLimit_integral_bound _ _ _ hbf
  have hmh s : |∫ t, h t ∂K s| ≤ ch := jointLimit_integral_bound _ _ _ hbh
  have hfh := product_bound f h hcf hbf hbh
  have hab := product_bound a b hca hba hbb
  have tower (u : α → ℝ) (v : β → ℝ) (hu : Measurable u) (hv : Measurable v)
      (cu cv : ℝ) (hcu : 0 ≤ cu) (hbu : ∀ s, |u s| ≤ cu) (hbv : ∀ t, |v t| ≤ cv) :
      (∫ p, u p.1 * v p.2 ∂(μ ⊗ₘ K)) = ∫ s, u s * ∫ t, v t ∂K s ∂μ := by
    have hi : Integrable (fun p : α × β => u p.1 * v p.2) (μ ⊗ₘ K) :=
      jointLimit_bounded_integrable _ _
      ((hu.comp measurable_fst).mul (hv.comp measurable_snd)) (cu*cv)
      (product_bound _ _ hcu (fun p => hbu p.1) (fun p => hbv p.2))
    rw [Measure.integral_compProd hi]
    apply integral_congr_ae
    filter_upwards with s
    exact integral_const_mul (u s) v
  have hi₁ : Integrable (fun s => a s*b s*(∫ t, f t*h t ∂K s)) μ :=
    jointLimit_bounded_integrable _ _ ((ha.mul hb).mul (hm _ (hf.mul hh)))
      ((ca*cb)*(cf*ch)) (product_bound _ _ (mul_nonneg hca hcb) hab
        (fun s => jointLimit_integral_bound _ _ _ hfh))
  have hi₂ : Integrable (fun s => a s*b s*((∫ t, f t ∂K s)*(∫ t, h t ∂K s))) μ :=
    jointLimit_bounded_integrable _ _ ((ha.mul hb).mul ((hm f hf).mul (hm h hh)))
      ((ca*cb)*(cf*ch)) (product_bound _ _ (mul_nonneg hca hcb) hab
        (product_bound _ _ hcf hmf hmh))
  unfold jointLimitCovariance
  simp_rw [mul_sub]
  rw [integral_sub hi₁ hi₂]
  have heq : (fun p : α × β => a p.1*f p.2*(b p.1*h p.2)) =
      (fun p => (a p.1*b p.1)*(f p.2*h p.2)) := by funext p; ring
  rw [heq, tower (fun s => a s*b s) (fun t => f t*h t) (ha.mul hb) (hf.mul hh)
    (ca*cb) (cf*ch) (mul_nonneg hca hcb) hab hfh,
    tower a f ha hf ca cf hca hba hbf, tower b h hb hh cb ch hcb hbb hbh]
  have heq₂ : (fun s => a s*(∫ t, f t ∂K s)*(b s*(∫ t, h t ∂K s))) =
      (fun s => a s*b s*((∫ t, f t ∂K s)*(∫ t, h t ∂K s))) := by funext s; ring
  rw [heq₂]
  ring

/-- Covariance commutes with measurable pushforward. -/
theorem jointLimit_covariance_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) (t : Ω → Ω') (ht : Measurable t)
    (f g : Ω' → ℝ) (hf : Measurable f) (hg : Measurable g) :
    jointLimitCovariance (μ.map t) f g = jointLimitCovariance μ (f ∘ t) (g ∘ t) := by
  unfold jointLimitCovariance
  have hfg : StronglyMeasurable (fun p => f p*g p) := (hf.mul hg).stronglyMeasurable
  rw [integral_map_of_stronglyMeasurable ht hfg,
    integral_map_of_stronglyMeasurable ht hf.stronglyMeasurable,
    integral_map_of_stronglyMeasurable ht hg.stronglyMeasurable]
  rfl

/-- A bounded base weight can be extracted from a mean absolute error. -/
theorem jointLimit_weight_error {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (a u v : Ω → ℝ)
    (ha : Measurable a) (hu : Measurable u) (hv : Measurable v)
    {ca cu : ℝ} (_hca : 0 ≤ ca) (hba : ∀ p, |a p| ≤ ca)
    (hbu : ∀ p, |u p| ≤ cu) (hbv : ∀ p, |v p| ≤ cu) :
    (∫ p, |a p*u p-a p*v p| ∂μ) ≤ ca * ∫ p, |u p-v p| ∂μ := by
  have hi := (jointLimit_bounded_integrable μ u hu cu hbu).sub
    (jointLimit_bounded_integrable μ v hv cu hbv)
  have hpoint p : |a p*u p-a p*v p| ≤ ca * |u p-v p| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hba p) (abs_nonneg _)
  have hj : Integrable (fun p => |a p*u p-a p*v p|) μ := by
    apply (hi.abs.const_mul ca).mono'
      (continuous_abs.measurable.comp ((ha.mul hu).sub (ha.mul hv))).aestronglyMeasurable
    filter_upwards with p
    change abs (abs (a p*u p-a p*v p)) ≤ ca*|u p-v p|
    rw [abs_abs]
    exact hpoint p
  calc
    _ ≤ ∫ p, ca*|u p-v p| ∂μ := integral_mono hj (hi.abs.const_mul ca) hpoint
    _ = _ := integral_const_mul _ _

/-- Quantitative weighted covariance estimate after replacing both conditional means.
This is a derived estimate, with error inputs used only in this proof helper. -/
theorem jointLimit_disintegrated_replacement {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (K : Kernel α β) [IsMarkovKernel K]
    (a b : α → ℝ) (f h : β → ℝ) (k l : α → ℝ)
    (ha : Measurable a) (hb : Measurable b) (hf : Measurable f) (hh : Measurable h)
    (hk : Measurable k) (hl : Measurable l)
    {ca cb cf ch ef eh : ℝ} (hca : 0 ≤ ca) (hcb : 0 ≤ cb) (hcf : 0 ≤ cf) (hch : 0 ≤ ch)
    (hba : ∀ p, |a p| ≤ ca) (hbb : ∀ p, |b p| ≤ cb)
    (hbf : ∀ p, |f p| ≤ cf) (hbh : ∀ p, |h p| ≤ ch)
    (hbk : ∀ p, |k p| ≤ cf) (hbl : ∀ p, |l p| ≤ ch)
    (hef : (∫ p, |(∫ s, f s ∂K p)-k p| ∂μ) ≤ ef)
    (heh : (∫ p, |(∫ s, h s ∂K p)-l p| ∂μ) ≤ eh) :
    |jointLimitCovariance (μ ⊗ₘ K) (fun p => a p.1*f p.2) (fun p => b p.1*h p.2) -
      jointLimitCovariance μ (fun p => a p*k p) (fun p => b p*l p)| ≤
      ca*cb*(∫ p, |jointLimitCovariance (K p) f h| ∂μ) +
        2*ca*cb*(ch*ef+cf*eh) := by
  let mf : α → ℝ := fun p => ∫ s, f s ∂K p
  let mh : α → ℝ := fun p => ∫ s, h s ∂K p
  have hmf : Measurable mf := (hf.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hmh : Measurable mh := (hh.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hbmf p : |mf p| ≤ cf := jointLimit_integral_bound _ _ _ hbf
  have hbmh p : |mh p| ≤ ch := jointLimit_integral_bound _ _ _ hbh
  have hcm : Measurable (fun p => jointLimitCovariance (K p) f h) := by
    exact ((hf.mul hh).stronglyMeasurable.integral_kernel (κ := K)).measurable.sub
      (hmf.mul hmh)
  have hcbound p : |jointLimitCovariance (K p) f h| ≤ 2*cf*ch := by
    exact (abs_sub _ _).trans (by
      have h₁ := jointLimit_integral_bound (K p) _ _ (product_bound f h hcf hbf hbh)
      have h₂ := product_bound mf mh hcf hbmf hbmh p
      linarith)
  have hci := jointLimit_bounded_integrable μ _ hcm (2*cf*ch) hcbound
  have hres : |∫ p, a p*b p*jointLimitCovariance (K p) f h ∂μ| ≤
      ca*cb*(∫ p, |jointLimitCovariance (K p) f h| ∂μ) := by
    calc
      _ ≤ ∫ p, |a p*b p*jointLimitCovariance (K p) f h| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ p, ca*cb*|jointLimitCovariance (K p) f h| ∂μ := by
        have hi : Integrable (fun p => |a p*b p*jointLimitCovariance (K p) f h|) μ :=
          (jointLimit_bounded_integrable μ _ ((ha.mul hb).mul hcm)
            ((ca*cb)*(2*cf*ch)) (product_bound _ _ (mul_nonneg hca hcb)
              (product_bound a b hca hba hbb) hcbound)).abs
        apply integral_mono hi (hci.abs.const_mul (ca*cb))
        intro p
        change |a p*b p*jointLimitCovariance (K p) f h| ≤ ca*cb*|jointLimitCovariance (K p) f h|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (product_bound a b hca hba hbb p) (abs_nonneg _)
      _ = _ := integral_const_mul _ _
  have hmean := jointLimit_covariance_error μ
    (fun p => a p*mf p) (fun p => b p*mh p) (fun p => a p*k p) (fun p => b p*l p)
    (ha.mul hmf) (hb.mul hmh) (ha.mul hk) (hb.mul hl)
    (mul_nonneg hca hcf) (mul_nonneg hcb hch)
    (product_bound a mf hca hba hbmf) (product_bound b mh hcb hbb hbmh)
    (product_bound a k hca hba hbk) (product_bound b l hcb hbb hbl)
  have he₁ := (jointLimit_weight_error μ a mf k ha hmf hk hca hba hbmf hbk).trans
    (mul_le_mul_of_nonneg_left hef hca)
  have he₂ := (jointLimit_weight_error μ b mh l hb hmh hl hcb hbb hbmh hbl).trans
    (mul_le_mul_of_nonneg_left heh hcb)
  have hmean' : |jointLimitCovariance μ (fun p => a p*mf p) (fun p => b p*mh p) -
      jointLimitCovariance μ (fun p => a p*k p) (fun p => b p*l p)| ≤
      2*ca*cb*(ch*ef+cf*eh) := by
    calc
      _ ≤ _ := hmean
      _ ≤ 2*(cb*ch)*(ca*ef) + 2*(ca*cf)*(cb*eh) :=
        add_le_add (mul_le_mul_of_nonneg_left he₁ (by positivity))
          (mul_le_mul_of_nonneg_left he₂ (by positivity))
      _ = _ := by ring
  rw [jointLimit_weighted_totalCovariance μ K a b f h ha hb hf hh
    hca hcb hcf hch hba hbb hbf hbh]
  calc
    _ = |(∫ p, a p*b p*jointLimitCovariance (K p) f h ∂μ) +
      (jointLimitCovariance μ (fun p => a p*mf p) (fun p => b p*mh p) -
        jointLimitCovariance μ (fun p => a p*k p) (fun p => b p*l p))| := by
      congr 1
      ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hres hmean')

/-- Covariance is bilinear under finite sums of bounded observables. -/
theorem jointLimit_covariance_finsetSum {Ω I J : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Finset I) (T : Finset J)
    (f : I → Ω → ℝ) (g : J → Ω → ℝ)
    (hf : ∀ i, Measurable (f i)) (hg : ∀ j, Measurable (g j))
    {c d : ℝ} (hc : 0 ≤ c) (hbf : ∀ i p, |f i p| ≤ c) (hbg : ∀ j p, |g j p| ≤ d) :
    jointLimitCovariance μ (fun p => ∑ i ∈ S, f i p) (fun p => ∑ j ∈ T, g j p) =
      ∑ i ∈ S, ∑ j ∈ T, jointLimitCovariance μ (f i) (g j) := by
  have hi i := jointLimit_bounded_integrable μ (f i) (hf i) c (hbf i)
  have hj j := jointLimit_bounded_integrable μ (g j) (hg j) d (hbg j)
  have hij i j : Integrable (fun p => f i p*g j p) μ :=
    jointLimit_bounded_integrable μ _ ((hf i).mul (hg j)) (c*d)
      (product_bound _ _ hc (hbf i) (hbg j))
  have hprod : (∫ p, (∑ i ∈ S, f i p)*(∑ j ∈ T, g j p) ∂μ) =
      ∑ i ∈ S, ∑ j ∈ T, ∫ p, f i p*g j p ∂μ := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [integral_finsetSum S (fun i _ => integrable_finsetSum T (fun j _ => hij i j))]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum T (fun j _ => hij i j)
  unfold jointLimitCovariance
  rw [hprod, integral_finsetSum S (fun i _ => hi i), integral_finsetSum T (fun j _ => hj j)]
  simp only [Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

end TiltedIsing.Impl
end
