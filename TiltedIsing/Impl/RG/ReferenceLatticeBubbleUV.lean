-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeBubbleProfile
public import TiltedIsing.Impl.RG.ReferenceDensityBubbleUV

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter Bornology MeasureTheory
open scoped Topology

/-- Uniform convergence of the regularized Ward integrand, including after an arbitrary
coordinate map. This supplies the varying-integrand estimate for the dual-lattice map. -/
theorem referenceLatticeBubbleUV_centeredDifference_uniform
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0))
    (T : (Fin 2 → ℝ) → ℝ × ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x,
      ‖(χ.chi (T x) : ℂ) *
          (((χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (T x) -
        (χ.chi (T x) : ℂ) * ((2 * (fderiv ℝ χ.chi (T x)) v : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (T x)‖ < ε := by
  intro ε hε
  filter_upwards [referenceLatticeProfile_centeredDifference_tendsto_uniform χ v δ hδpos hδ
    (ε / 2) (by positivity)] with n hn x
  have hc : ‖(χ.chi (T x) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (χ.chi_nonneg _)]
    exact χ.chi_le_one _
  have hd := hn (T x)
  have hi := referenceDensityBubbleRegularizedInverse_norm_le ω (T x)
  rw [show (χ.chi (T x) : ℂ) *
          (((χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (T x) -
        (χ.chi (T x) : ℂ) * ((2 * (fderiv ℝ χ.chi (T x)) v : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (T x) =
        (χ.chi (T x) : ℂ) *
          ((((χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n -
            2 * (fderiv ℝ χ.chi (T x)) v : ℝ) : ℂ)) *
          referenceDensityBubbleRegularizedInverse ω (T x) by push_cast; ring]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hc ⊢
  have hd0 : 0 ≤ |(χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n -
      2 * (fderiv ℝ χ.chi (T x)) v| := abs_nonneg _
  have hi0 : 0 ≤ ‖referenceDensityBubbleRegularizedInverse ω (T x)‖ := norm_nonneg _
  have hfirst : |χ.chi (T x)| *
      |(χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n -
        2 * (fderiv ℝ χ.chi (T x)) v| ≤
      |(χ.chi (T x + δ n • v) - χ.chi (T x - δ n • v)) / δ n -
        2 * (fderiv ℝ χ.chi (T x)) v| := by nlinarith
  have hsecond := mul_le_mul hfirst hi hi0 (by positivity)
  nlinarith

/-- The centered cutoff difference vanishes in the regularization disk when its shift is
at most one half. -/
theorem referenceLatticeBubbleUV_difference_zero_inner
    (χ : ReferenceLatticeProfile) (q u : ℝ × ℝ)
    (hq : momentumNorm q ≤ 1 / 2) (hu : momentumNorm u ≤ 1 / 2) :
    χ.chi (q + u) - χ.chi (q - u) = 0 := by
  have hp : momentumNorm (q + u) ≤ 1 := by
    have h := referenceDensityMomentumNorm_add_le q u
    linarith
  have hn : momentumNorm (-u) = momentumNorm u := by simp [momentumNorm]
  have hm : momentumNorm (q - u) ≤ 1 := by
    have h := referenceDensityMomentumNorm_add_le q (-u)
    rw [hn] at h
    simpa only [sub_eq_add_neg] using (show momentumNorm (q + -u) ≤ 1 by linarith)
  rw [χ.chi_one _ hp, χ.chi_one _ hm, sub_self]

/-- The transition integrand in physical momentum coordinates. -/
noncomputable def referenceLatticeBubbleUVIntegrand
    (χ : ReferenceLatticeProfile) (ω : Bool) (v q : ℝ × ℝ) : ℂ :=
  (χ.chi q : ℂ) * ((2 * (fderiv ℝ χ.chi q) v : ℝ) : ℂ) *
    referenceDensityBubbleRegularizedInverse ω q

/-- The transition integrand is continuous for every admissible cutoff. -/
theorem referenceLatticeBubbleUVIntegrand_continuous
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ) :
    Continuous (referenceLatticeBubbleUVIntegrand χ ω v) := by
  have hc : Continuous fun q : ℝ × ℝ => (χ.chi q : ℂ) :=
    Complex.continuous_ofReal.comp χ.chi_contDiff.continuous
  have hd : Continuous fun q : ℝ × ℝ => ((fderiv ℝ χ.chi q) v : ℂ) := by
    exact Complex.continuous_ofReal.comp
      ((χ.chi_contDiff.continuous_fderiv_apply (by norm_num)).comp
        (continuous_id.prodMk continuous_const))
  have hn : Continuous fun q : ℝ × ℝ =>
      star (referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) := by
    apply Complex.continuous_conj.comp
    cases ω <;> simp [referenceDensityDiracDispersion] <;> fun_prop
  have hden : Continuous fun q : ℝ × ℝ =>
      ((max (momentumNorm q ^ 2) (1 / 4 : ℝ) : ℝ) : ℂ) := by
    have hr : Continuous momentumNorm := by fun_prop [momentumNorm]
    exact Complex.continuous_ofReal.comp
      (continuous_max.comp ((hr.pow 2).prodMk continuous_const))
  have hne (q : ℝ × ℝ) :
      ((max (momentumNorm q ^ 2) (1 / 4 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  exact hc.mul (by norm_num; exact hd.const_mul 2) |>.mul (hn.div hden hne)

/-- The physical transition integrand is supported in the radius-two cutoff region. -/
theorem referenceLatticeBubbleUVIntegrand_hasCompactSupport
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ) :
    HasCompactSupport (referenceLatticeBubbleUVIntegrand χ ω v) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2)
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hdist : 2 < dist q (0 : ℝ × ℝ) := by
    exact lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hq)
  have hnorm : 2 < ‖q‖ := by simpa only [dist_zero_right] using hdist
  have hrad : 2 < momentumNorm q := lt_of_lt_of_le hnorm (momentumProductNorm_le q)
  simp [referenceLatticeBubbleUVIntegrand, χ.chi_zero q hrad.le]

/-- The physical transition integrand is uniformly continuous. -/
theorem referenceLatticeBubbleUVIntegrand_uniformContinuous
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ) :
    UniformContinuous (referenceLatticeBubbleUVIntegrand χ ω v) :=
  (referenceLatticeBubbleUVIntegrand_continuous χ ω v).uniformContinuous_of_tendsto_cocompact
    (referenceLatticeBubbleUVIntegrand_hasCompactSupport χ ω v).is_zero_at_infty

/-- Half-shifted sums of the physical profile difference converge on any coordinate box.
The coordinate map may be the dual-lattice linear map. -/
theorem referenceLatticeBubbleUV_riemann_tendsto
    (χ : ReferenceLatticeProfile) (ω : Bool) (v : ℝ × ℝ)
    (T : (Fin 2 → ℝ) → ℝ × ℝ) (hT : UniformContinuous T)
    (a b : Fin 2 → ℝ) :
    Tendsto
      (referenceDensityHalfShiftedComplexRiemannSumSeq (Set.Icc a b)
        (fun n x => (χ.chi (T x) : ℂ) *
          (((χ.chi (T x + (((n + 1 : ℕ) : ℝ)⁻¹) • v) -
             χ.chi (T x - (((n + 1 : ℕ) : ℝ)⁻¹) • v)) /
              (((n + 1 : ℕ) : ℝ)⁻¹) : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω (T x))) atTop
      (𝓝 (∫ x in Set.Icc a b, referenceLatticeBubbleUVIntegrand χ ω v (T x))) := by
  have hc : Continuous (fun x => referenceLatticeBubbleUVIntegrand χ ω v (T x)) :=
    (referenceLatticeBubbleUVIntegrand_continuous χ ω v).comp hT.continuous
  have hu : UniformContinuous (fun x => referenceLatticeBubbleUVIntegrand χ ω v (T x)) :=
    (referenceLatticeBubbleUVIntegrand_uniformContinuous χ ω v).comp hT
  have hi : IntegrableOn (fun x => referenceLatticeBubbleUVIntegrand χ ω v (T x))
      (Set.Icc a b) := hc.continuousOn.integrableOn_compact isCompact_Icc
  apply referenceDensityHalfShiftedComplexRiemannSumSeq_tendsto_integral _ _ _ hc hu hi
    (Metric.isBounded_Icc _ _) measurableSet_Icc Set.ordConnected_Icc.null_frontier
  have hδ : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [referenceLatticeBubbleUVIntegrand] using
    (referenceLatticeBubbleUV_centeredDifference_uniform χ ω v
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹)) (fun n => by positivity) hδ T)

/-- The regularized centered quotient reproduces the Ward numerator at every momentum,
provided the shift stays within the inner cutoff plateau. -/
theorem referenceLatticeBubbleUV_quotient_eq_wardTerm
    (χ : ReferenceLatticeProfile) (ω : Bool) (q u : ℝ × ℝ)
    (δ : ℝ) (hδ : δ ≠ 0) (hu : momentumNorm u ≤ 1 / 2) :
    (δ : ℂ) * (χ.chi q : ℂ) *
        (((χ.chi (q + u) - χ.chi (q - u)) / δ : ℝ) : ℂ) *
          referenceDensityBubbleRegularizedInverse ω q =
      (χ.chi q : ℂ) *
        ((χ.chi (q + u) : ℂ) - (χ.chi (q - u) : ℂ)) /
          referenceDensityDiracDispersion ω ((q.1 : ℂ) + Complex.I * (q.2 : ℂ)) := by
  by_cases hq : momentumNorm q ≤ 1 / 2
  · have hz := referenceLatticeBubbleUV_difference_zero_inner χ q u hq hu
    have hzc : (χ.chi (q + u) : ℂ) - (χ.chi (q - u) : ℂ) = 0 := by
      exact_mod_cast hz
    simp [hz, hzc]
  · rw [referenceDensityBubbleRegularizedInverse_eq_inv ω q (le_of_not_ge hq)]
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ
    push_cast
    field_simp [hδc]

end TiltedIsing.Impl.RG
