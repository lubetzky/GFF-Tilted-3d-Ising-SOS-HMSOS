-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeProfile
import TiltedIsing.Impl.RG.ReferenceDensityBubbleLimit

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter
open scoped Pointwise Topology

private theorem referenceLatticeProfile_hasCompactSupport (χ : ReferenceLatticeProfile) :
    HasCompactSupport χ.chi := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℝ × ℝ) 2)
  apply Function.support_subset_iff'.mpr
  intro q hq
  have hdist : 2 < dist q (0 : ℝ × ℝ) := by
    exact lt_of_not_ge (by simpa only [Metric.mem_closedBall] using hq)
  have hnorm : 2 < ‖q‖ := by simpa only [dist_zero_right] using hdist
  have hrad : 2 < momentumNorm q := lt_of_lt_of_le hnorm (momentumProductNorm_le q)
  exact χ.chi_zero q hrad.le

private theorem referenceLatticeProfile_fderiv_uniformContinuous (χ : ReferenceLatticeProfile) :
    UniformContinuous (fderiv ℝ χ.chi) := by
  have hcont : Continuous (fderiv ℝ χ.chi) :=
    χ.chi_contDiff.continuous_fderiv (by norm_num)
  have hcompact : HasCompactSupport (fderiv ℝ χ.chi) :=
    (referenceLatticeProfile_hasCompactSupport χ).fderiv (𝕜 := ℝ)
  exact hcont.uniformContinuous_of_tendsto_cocompact hcompact.is_zero_at_infty

private theorem referenceLatticeProfile_centeredDifference_uniform
    (χ : ReferenceLatticeProfile) (v : ℝ × ℝ) :
    ∀ ε > 0, ∃ η > 0, ∀ δ, 0 < δ → δ < η → ∀ x : ℝ × ℝ,
      |(χ.chi (x + δ • v) - χ.chi (x - δ • v)) / δ -
        2 * (fderiv ℝ χ.chi x) v| < ε := by
  intro ε hε
  let ε' : ℝ := ε / (2 * (‖v‖ + 1))
  have hε' : 0 < ε' := by dsimp [ε']; positivity
  obtain ⟨δ₀, hδ₀, hclose⟩ :=
    Metric.uniformContinuous_iff.mp (referenceLatticeProfile_fderiv_uniformContinuous χ)
      ε' hε'
  refine ⟨δ₀ / (‖v‖ + 1), div_pos hδ₀ (by positivity), ?_⟩
  intro δ hδ hδη x
  let line : ℝ → ℝ := fun t => χ.chi (x + t • v)
  let lineDeriv : ℝ → ℝ := fun t => (fderiv ℝ χ.chi (x + t • v)) v
  have hlineCont : ContinuousOn line (Set.Icc (-δ) δ) := by
    apply (χ.chi_contDiff.continuous.comp ?_).continuousOn
    fun_prop
  have hlineDeriv (t : ℝ) : HasDerivAt line (lineDeriv t) t := by
    have hvec : HasDerivAt (fun s : ℝ => x + s • v) v t := by
      convert (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v) using 1 <;>
        ext s <;> simp
    have hcut : HasFDerivAt χ.chi
        (fderiv ℝ χ.chi (x + t • v)) (x + t • v) := by
      exact (χ.chi_contDiff.contDiffAt.differentiableAt (by simp)).hasFDerivAt
    simpa only [line, lineDeriv, Function.comp_def] using
      HasFDerivAt.comp_hasDerivAt t hcut hvec
  have hMVT := exists_hasDerivAt_eq_slope line lineDeriv (by linarith) hlineCont
    (fun t ht => hlineDeriv t)
  obtain ⟨c, hc, hslope⟩ := hMVT
  have hcabs : |c| < δ := abs_lt.mpr ⟨by linarith [hc.1], hc.2⟩
  have hdistance : dist (x + c • v) x < δ₀ := by
    rw [dist_eq_norm]
    calc
      ‖(x + c • v) - x‖ = |c| * ‖v‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ < (δ₀ / (‖v‖ + 1)) * (‖v‖ + 1) := by
        have hv : 0 ≤ ‖v‖ := norm_nonneg _
        nlinarith [hcabs, hδη, hδ₀]
      _ = δ₀ := by field_simp
  have hderivClose := hclose hdistance
  have hoperator :
      ‖(fderiv ℝ χ.chi (x + c • v) -
          fderiv ℝ χ.chi x) v‖ ≤ ε' * ‖v‖ := by
    calc
      _ ≤ ‖fderiv ℝ χ.chi (x + c • v) -
          fderiv ℝ χ.chi x‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε' * ‖v‖ := by
        exact mul_le_mul_of_nonneg_right
          (le_of_lt (by simpa [dist_eq_norm] using hderivClose))
          (norm_nonneg _)
  have hδne : δ ≠ 0 := ne_of_gt hδ
  have hslope' :
      (χ.chi (x + δ • v) - χ.chi (x - δ • v)) / δ =
        2 * lineDeriv c := by
    calc
      _ = 2 * ((line δ - line (-δ)) / (δ - (-δ))) := by
        change (χ.chi (x + δ • v) -
            χ.chi (x - δ • v)) / δ =
          2 * ((χ.chi (x + δ • v) -
            χ.chi (x + (-δ) • v)) / (δ - (-δ)))
        have hneg : x + (-δ) • v = x - δ • v := by
          rw [neg_smul, sub_eq_add_neg]
        rw [hneg]
        field_simp
        ring
      _ = 2 * lineDeriv c := by rw [← hslope]
  rw [hslope']
  have hrealnorm : |lineDeriv c - (fderiv ℝ χ.chi x) v| ≤ ε' * ‖v‖ := by
    have hnorm := hoperator
    simpa [lineDeriv, Real.norm_eq_abs] using hnorm
  rw [show 2 * lineDeriv c - 2 * (fderiv ℝ χ.chi x) v =
      2 * (lineDeriv c - (fderiv ℝ χ.chi x) v) by ring,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    2 * |lineDeriv c - (fderiv ℝ χ.chi x) v|
      ≤ 2 * (ε' * ‖v‖) := mul_le_mul_of_nonneg_left hrealnorm (by norm_num)
    _ < ε := by
      have hv : 0 ≤ ‖v‖ := norm_nonneg _
      have hratio : ‖v‖ / (‖v‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]
        linarith
      calc
        2 * (ε' * ‖v‖) = ε * (‖v‖ / (‖v‖ + 1)) := by
          dsimp [ε']
          field_simp
        _ < ε := by simpa using mul_lt_mul_of_pos_left hratio hε

/-- The centered finite difference of the radial cutoff at mesh 1/(n+1). -/
noncomputable def referenceLatticeProfileDifferenceQuotient
    (χ : ReferenceLatticeProfile) (v : ℝ × ℝ) (n : ℕ) (x : ℝ × ℝ) : ℝ :=
  (χ.chi (x + (((n + 1 : ℕ) : ℝ)⁻¹) • v) -
    χ.chi (x - (((n + 1 : ℕ) : ℝ)⁻¹) • v)) /
      (((n + 1 : ℕ) : ℝ)⁻¹)

/-- The actual profile's centered difference quotients converge uniformly in momentum to its
directional derivative. This is the Taylor input for the ultraviolet transition-annulus Riemann
sum. -/
theorem referenceLatticeProfileDifferenceQuotient_eventually_uniform
    (χ : ReferenceLatticeProfile) (v : ℝ × ℝ) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ × ℝ,
      |referenceLatticeProfileDifferenceQuotient χ v n x -
        2 * (fderiv ℝ χ.chi x) v| < ε := by
  intro ε hε
  obtain ⟨η, hη, hdiff⟩ :=
    referenceLatticeProfile_centeredDifference_uniform χ v ε hε
  have hevent : ∀ᶠ n : ℕ in atTop, (((n + 1 : ℕ) : ℝ)⁻¹) < η := by
    simpa only [one_div, Nat.cast_add, Nat.cast_one] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds hη)
  filter_upwards [hevent] with n hn x
  have hpos : 0 < (((n + 1 : ℕ) : ℝ)⁻¹) := by positivity
  simpa [referenceLatticeProfileDifferenceQuotient] using
    hdiff (((n + 1 : ℕ) : ℝ)⁻¹) hpos hn x

/-- Uniform convergence of centered profile differences along any positive mesh tending to zero. -/
theorem referenceLatticeProfile_centeredDifference_tendsto_uniform
    (χ : ReferenceLatticeProfile) (v : ℝ × ℝ) (δ : ℕ → ℝ)
    (hδpos : ∀ n, 0 < δ n) (hδ : Tendsto δ atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ × ℝ,
      |(χ.chi (x + δ n • v) - χ.chi (x - δ n • v)) / δ n -
        2 * (fderiv ℝ χ.chi x) v| < ε := by
  intro ε hε
  obtain ⟨η, hη, hdiff⟩ := referenceLatticeProfile_centeredDifference_uniform χ v ε hε
  filter_upwards [hδ.eventually (Iio_mem_nhds hη)] with n hn x
  exact hdiff (δ n) (hδpos n) hn x

/-- The radial profile has the universal transition moment in the bubble calculation. -/
theorem referenceLatticeProfile_radial_transition_integral (χ : ReferenceLatticeProfile) :
    (∫ r in (1 : ℝ)..2, χ.chi (r, 0) * deriv (fun t : ℝ => χ.chi (t, 0)) r) =
      -(1 / 2 : ℝ) := by
  let f : ℝ → ℝ := fun r => χ.chi (r, 0)
  have hf : ContDiff ℝ 1 f :=
    (χ.chi_contDiff.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
  have hd : ∀ r, HasDerivAt f (deriv f r) r :=
    fun r => (hf.contDiffAt.differentiableAt_one).hasDerivAt
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := (1 : ℝ)) (b := 2) (f := f) (f' := deriv f) (g := fun x : ℝ => x)
    (fun x _ => hd x) hf.continuous_deriv_one.continuousOn continuous_id
  have h1 : f 1 = 1 := χ.chi_one (1, 0) (by norm_num [momentumNorm])
  have h2 : f 2 = 0 := χ.chi_zero (2, 0) (by norm_num [momentumNorm])
  rw [h1, h2, integral_id] at hsub
  convert hsub using 1 <;> norm_num [f]

end TiltedIsing.Impl.RG
