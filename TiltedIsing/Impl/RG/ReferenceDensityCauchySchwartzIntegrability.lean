-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityHeatKernelFourier
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Reciprocal-distance weights for Schwartz pairings

In two dimensions a Schwartz function divided by the Euclidean radius is integrable: the radius
singularity is locally integrable and the Schwartz decay controls infinity. These estimates are
the absolute-integrability inputs in the heat-time and spatial pairings of the planar Cauchy
kernel (§5.7.3 [`sec:height-gaussianity`]).
-/

@[expose] public section

open MeasureTheory
open scoped Topology
open scoped FourierTransform

namespace TiltedIsing.Impl.RG

/-- A Schwartz function on the plane remains integrable after multiplication by the reciprocal
Euclidean radius. The value at the origin uses Lean's totalized inverse and does not affect the
Lebesgue integral. -/
theorem referenceDensitySchwartz_reciprocalRadius_integrable
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Integrable (fun x : ReferenceDensityGreenPlane => ‖ψ x‖ / ‖x‖) := by
  let f : ReferenceDensityGreenPlane → ℝ := fun x => ‖ψ x‖ / ‖x‖
  have hfmeas : Measurable f := by
    dsimp [f]
    fun_prop
  have hfae : AEStronglyMeasurable f volume := hfmeas.aestronglyMeasurable
  have hC : 0 ≤ (SchwartzMap.seminorm ℝ 0 0) ψ := by positivity
  have hball : IntegrableOn f (Metric.ball (0 : ReferenceDensityGreenPlane) 1) volume := by
    apply integrableOn_ball_of_norm_le_rpow
      (by norm_num [ReferenceDensityGreenPlane])
      (by norm_num [ReferenceDensityGreenPlane] :
        (1 : ℝ) < Module.finrank ℝ ReferenceDensityGreenPlane)
    · filter_upwards with x
      by_cases hx : x = 0
      · subst x
        simp [f]
      · have hxnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
        have hseminorm := SchwartzMap.norm_le_seminorm ℝ ψ x
        change ‖ψ x‖ ≤ (SchwartzMap.seminorm ℝ 0 0) ψ at hseminorm
        have hdiv : ‖ψ x‖ / ‖x‖ ≤
            (SchwartzMap.seminorm ℝ 0 0) ψ / ‖x‖ :=
          div_le_div_of_nonneg_right hseminorm (norm_nonneg _)
        have hrpow : ‖x‖ ^ (-1 : ℝ) = ‖x‖⁻¹ := Real.rpow_neg_one _
        simpa [f, hrpow, div_eq_mul_inv] using hdiv
    · exact hfae
  have hψ : Integrable (fun x : ReferenceDensityGreenPlane => ‖ψ x‖) :=
    ψ.integrable.norm
  have houter : IntegrableOn f (Metric.ball (0 : ReferenceDensityGreenPlane) 1)ᶜ volume := by
    have houtermeas : AEStronglyMeasurable f
        (volume.restrict (Metric.ball (0 : ReferenceDensityGreenPlane) 1)ᶜ) :=
      hfae.restrict
    refine (hψ.restrict (s := (Metric.ball (0 : ReferenceDensityGreenPlane) 1)ᶜ)).mono'
      houtermeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with x hx
    have hxnorm : 1 ≤ ‖x‖ := by
      have hx' : ¬ ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero] using hx
      exact le_of_not_gt hx'
    dsimp [f]
    have hbound : ‖ψ x‖ / ‖x‖ ≤ ‖ψ x‖ := div_le_self (norm_nonneg _) hxnorm
    simpa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      using hbound
  have hall : IntegrableOn f
      (Metric.ball (0 : ReferenceDensityGreenPlane) 1 ∪
        (Metric.ball (0 : ReferenceDensityGreenPlane) 1)ᶜ) volume :=
    (integrableOn_union).2 ⟨hball, houter⟩
  have hwhole : IntegrableOn f Set.univ volume := by
    simpa only [Set.union_compl_self] using hall
  simpa only [integrableOn_univ] using hwhole

/-- The absolute Fourier-side majorant for the heat-time exchange is integrable. At nonzero `k`,
the scalar heat-time integral is `1/‖k‖²`, so the displayed weight is exactly
`‖𝓕 ψ k‖ / ‖k‖`; at zero both sides vanish by the radial prefactor. -/
theorem referenceDensityFourierHeatMajorant_integrable
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Integrable (fun k : ReferenceDensityGreenPlane =>
      ‖𝓕 ψ k‖ * ‖k‖ *
        (∫ s : ℝ in Set.Ioi 0, Real.exp (-(s * ‖k‖ ^ 2)))) := by
  have hbase := referenceDensitySchwartz_reciprocalRadius_integrable (𝓕 ψ)
  refine hbase.congr (Filter.Eventually.of_forall fun k => ?_)
  by_cases hk : k = 0
  · simp [hk]
  · have hr : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hheat :
        (∫ s : ℝ in Set.Ioi 0, Real.exp (-(s * ‖k‖ ^ 2))) = 1 / ‖k‖ ^ 2 := by
      have harg : (fun s : ℝ => Real.exp (-(s * ‖k‖ ^ 2))) =
          fun s => Real.exp (-(‖k‖ ^ 2) * s) := by
        funext s
        congr 1
        ring
      have hsq : 0 < ‖k‖ ^ 2 := sq_pos_of_pos hr
      have ha : -(‖k‖ ^ 2) < 0 := neg_neg_of_pos hsq
      rw [harg, integral_exp_mul_Ioi ha 0]
      simp [hr.ne']
    change ‖𝓕 ψ k‖ / ‖k‖ =
      ‖𝓕 ψ k‖ * ‖k‖ *
        (∫ s : ℝ in Set.Ioi 0, Real.exp (-(s * ‖k‖ ^ 2)))
    rw [hheat]
    have hcalc : ‖𝓕 ψ k‖ * ‖k‖ * (1 / ‖k‖ ^ 2) = ‖𝓕 ψ k‖ / ‖k‖ := by
      field_simp [hr.ne']
    exact hcalc.symm

/-! ### Heat-time Fourier majorant

```lean
theorem referenceDensityFourierHeatMajorant_integrable
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Integrable (fun k : ReferenceDensityGreenPlane =>
      ‖𝓕 ψ k‖ * ‖k‖ *
        (∫ s : ℝ in Set.Ioi 0, Real.exp (-(s * ‖k‖ ^ 2))))
```

- Test: `ψ` is an arbitrary Schwartz function on the Fourier plane.
- Conclusion: the integrated absolute heat-time weight is integrable; for nonzero momentum its
  radial factor is `‖𝓕 ψ k‖ / ‖k‖`.
 -/

private theorem referenceDensityProductNorm_le_momentumNorm (q : ℝ × ℝ) :
    ‖q‖ ≤ momentumNorm q := by
  have h₁ : |q.1| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.1| = Real.sqrt (q.1 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])
  have h₂ : |q.2| ≤ momentumNorm q := by
    unfold momentumNorm
    calc
      |q.2| = Real.sqrt (q.2 ^ 2) := by rw [Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt (q.1 ^ 2 + q.2 ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])
  simpa [Prod.norm_def, Real.norm_eq_abs] using max_le h₁ h₂

/-- A Schwartz function in the source's ordered coordinates is integrable against the inverse
Euclidean radius. This is the spatial absolute-integrability input for Tonelli in the Cauchy
heat-profile pairing. -/
theorem referenceDensityProductSchwartz_reciprocalMomentumNorm_integrable
    (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    Integrable (fun q : ℝ × ℝ => ‖ψ q‖ / momentumNorm q) := by
  let f : ℝ × ℝ → ℝ := fun q => ‖ψ q‖ / momentumNorm q
  have hfmeas : Measurable f := by
    dsimp [f]
    fun_prop [momentumNorm]
  have hfae : AEStronglyMeasurable f (volume.prod volume) := hfmeas.aestronglyMeasurable
  have hball : IntegrableOn f (Metric.ball (0 : ℝ × ℝ) 1) (volume.prod volume) := by
    apply integrableOn_ball_of_norm_le_rpow
      (by norm_num : 1 ≤ Module.finrank ℝ (ℝ × ℝ))
      (by norm_num : (1 : ℝ) < Module.finrank ℝ (ℝ × ℝ))
    · filter_upwards with q
      by_cases hq : q = 0
      · subst q
        have hzero : momentumNorm (0 : ℝ × ℝ) = 0 := by simp [momentumNorm]
        change ‖‖ψ (0 : ℝ × ℝ)‖ / momentumNorm (0 : ℝ × ℝ)‖ ≤ _
        rw [hzero]
        simp
      · have hqnorm : 0 < ‖q‖ := norm_pos_iff.mpr hq
        have hr : 0 < momentumNorm q := lt_of_lt_of_le hqnorm
          (referenceDensityProductNorm_le_momentumNorm q)
        have hseminorm := SchwartzMap.norm_le_seminorm ℝ ψ q
        change ‖ψ q‖ ≤ (SchwartzMap.seminorm ℝ 0 0) ψ at hseminorm
        have hrad := referenceDensityProductNorm_le_momentumNorm q
        have hratio : ‖ψ q‖ / momentumNorm q ≤
            (SchwartzMap.seminorm ℝ 0 0) ψ / ‖q‖ := by
          exact (div_le_div_of_nonneg_left (norm_nonneg _) hqnorm hrad).trans
            (div_le_div_of_nonneg_right hseminorm (norm_nonneg _))
        have hnormf : ‖f q‖ = ‖ψ q‖ / momentumNorm q := by
          change |‖ψ q‖ / momentumNorm q| = ‖ψ q‖ / momentumNorm q
          exact abs_of_nonneg (div_nonneg (norm_nonneg _) (momentumNorm_nonneg _))
        rw [hnormf]
        calc
          ‖ψ q‖ / momentumNorm q ≤
              (SchwartzMap.seminorm ℝ 0 0) ψ / ‖q‖ := hratio
          _ = (SchwartzMap.seminorm ℝ 0 0) ψ * ‖q‖ ^ (-1 : ℝ) := by
            rw [Real.rpow_neg_one]
            ring
    · exact hfae
  have hψ : Integrable (fun q : ℝ × ℝ => ‖ψ q‖) (volume.prod volume) :=
    ψ.integrable.norm
  have houter : IntegrableOn f (Metric.ball (0 : ℝ × ℝ) 1)ᶜ
      (volume.prod volume) := by
    have houtermeas : AEStronglyMeasurable f
        ((volume.prod volume).restrict (Metric.ball (0 : ℝ × ℝ) 1)ᶜ) := hfae.restrict
    refine (hψ.restrict (s := (Metric.ball (0 : ℝ × ℝ) 1)ᶜ)).mono' houtermeas ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with q hq
    have hqnorm : 1 ≤ ‖q‖ := by
      have hq' : ¬ ‖q‖ < 1 := by simpa [Metric.mem_ball, dist_zero] using hq
      exact le_of_not_gt hq'
    have hrad : 1 ≤ momentumNorm q := hqnorm.trans
      (referenceDensityProductNorm_le_momentumNorm q)
    dsimp [f]
    have hbound : ‖ψ q‖ / momentumNorm q ≤ ‖ψ q‖ := div_le_self (norm_nonneg _) hrad
    calc
      ‖‖ψ q‖ / momentumNorm q‖ = ‖ψ q‖ / momentumNorm q := by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (momentumNorm_nonneg _))]
      _ ≤ ‖ψ q‖ := hbound
  have hall : IntegrableOn f
      (Metric.ball (0 : ℝ × ℝ) 1 ∪ (Metric.ball (0 : ℝ × ℝ) 1)ᶜ)
      (volume.prod volume) := (integrableOn_union).2 ⟨hball, houter⟩
  have hwhole : IntegrableOn f Set.univ (volume.prod volume) := by
    simpa only [Set.union_compl_self] using hall
  rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
  change Integrable f (volume.prod volume)
  rw [← integrableOn_univ]
  exact hwhole

/-! ### Reciprocal-momentum Schwartz integrability

```lean
theorem referenceDensityProductSchwartz_reciprocalMomentumNorm_integrable
    (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    Integrable (fun q : ℝ × ℝ => ‖ψ q‖ / momentumNorm q)
```

- Test: `ψ` is an arbitrary Schwartz function in the ordered planar coordinates.
- Conclusion: the test's norm divided by Euclidean momentum radius is integrable, by local
  integrability of the two-dimensional radius singularity and Schwartz decay at infinity.
 -/

/-! ### Reciprocal-radius Schwartz integrability

```lean
theorem referenceDensitySchwartz_reciprocalRadius_integrable
    (ψ : SchwartzMap ReferenceDensityGreenPlane ℂ) :
    Integrable (fun x : ReferenceDensityGreenPlane => ‖ψ x‖ / ‖x‖)
```

- Test: `ψ` is an arbitrary Schwartz function on the Euclidean plane.
- Conclusion: its reciprocal-radius weighted norm is integrable; near zero the exponent `−1` is
  below the ambient dimension two, and outside the unit ball the weight is at most one.
 -/

end TiltedIsing.Impl.RG
