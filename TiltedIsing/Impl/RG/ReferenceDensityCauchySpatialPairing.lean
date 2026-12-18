-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCauchySchwartzIntegrability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic

/-!
# Spatial heat-profile pairing for the Cauchy kernel

This module formalizes the integrable heat-time weight and the spatial Fubini pairing used in the
planar Cauchy-kernel identification (§5.7.3 [`sec:height-gaussianity`]).
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The positive-time scalar factor in the differentiated planar heat Gaussian is integrable. -/
private theorem referenceDensityCauchyHeatWeight_integrable (r : ℝ) (hr : 0 < r) :
    IntegrableOn (fun s : ℝ => Real.exp (-(r ^ 2 / (4 * s))) / s ^ 2) (Ioi 0) := by
  let a : ℝ := r ^ 2 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have hbase : IntegrableOn (fun t : ℝ => Real.exp (-a * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hchange :=
    (integrableOn_Ioi_comp_rpow_iff (fun t : ℝ => Real.exp (-a * t))
      (p := (-1 : ℝ)) (by norm_num)).2 hbase
  refine hchange.congr_fun (fun s hs => ?_) measurableSet_Ioi
  have hs : 0 < s := hs
  have hpow : s ^ ((-1 : ℝ) - 1) = s⁻¹ ^ 2 := by
    rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg hs.le]
    norm_num [Real.rpow_natCast]
  have hrecip : s ^ (-1 : ℝ) = s⁻¹ := Real.rpow_neg_one _
  have hexp : -a * s⁻¹ = -(r ^ 2 / (4 * s)) := by
    dsimp [a]
    field_simp
  change (|(-1 : ℝ)| * s ^ ((-1 : ℝ) - 1)) * Real.exp (-a * s ^ (-1 : ℝ)) = _
  rw [hpow, hrecip, show |(-1 : ℝ)| = 1 by norm_num, hexp]
  field_simp [ne_of_gt hs] <;> ring

/-- The spatial heat profile has norm `|x|/(8π)` times its nonnegative scalar Gaussian factor. -/
private theorem referenceDensityCauchyHeatProfile_norm
    (chirality : Bool) (x : ℝ × ℝ) (s : ℝ) :
    ‖referenceDensityCauchyHeatProfile chirality x s‖ =
      (momentumNorm x / (8 * Real.pi)) *
        (Real.exp (-(momentumNorm x ^ 2 / (4 * s))) / s ^ 2) := by
  have hnum : (x.1 : ℂ) - Complex.I * (((if chirality then x.2 else -x.2 : ℝ) : ℂ)) =
      -Complex.I * star (referenceDensityShellDispersion chirality x) := by
    cases chirality <;>
      simp [referenceDensityShellDispersion, referenceDensityDiracDispersion,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_I] <;> ring_nf
    all_goals rw [Complex.I_sq]
    all_goals ring
  have hden : 0 < 8 * Real.pi := by positivity
  have hcoef :
      ‖(((x.1 : ℂ) - Complex.I * (((if chirality then x.2 else -x.2 : ℝ) : ℂ))) /
        ((8 * Real.pi : ℝ) : ℂ))‖ = momentumNorm x / (8 * Real.pi) := by
    rw [hnum, norm_div, norm_mul, norm_neg, Complex.norm_I, norm_star,
      referenceDensityShellDispersion_norm]
    simp [Complex.norm_real, abs_of_pos hden]
  unfold referenceDensityCauchyHeatProfile
  have hscalar : 0 ≤ Real.exp (-(momentumNorm x ^ 2 / (4 * s))) / s ^ 2 := by
    positivity
  have hcast :
      ‖((Real.exp (-(momentumNorm x ^ 2 / (4 * s))) / s ^ 2 : ℝ) : ℂ)‖ =
        Real.exp (-(momentumNorm x ^ 2 / (4 * s))) / s ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hscalar]
  rw [norm_mul, hcoef, hcast]

/-- The spatial test paired with the differentiated heat Gaussian is absolutely integrable on the
product of positive heat time and the plane. This is the hypothesis needed to exchange the two
integrals by Fubini. -/
theorem referenceDensityCauchySpatialHeatIntegrand_integrable
    (chirality : Bool) (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    Integrable
      (fun st : ℝ × (ℝ × ℝ) =>
        ψ st.2 * referenceDensityCauchyHeatProfile chirality st.2 st.1)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
  let f : ℝ × (ℝ × ℝ) → ℂ := fun st =>
    ψ st.2 * referenceDensityCauchyHeatProfile chirality st.2 st.1
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hfmeas : Measurable f := by
    dsimp [f]
    fun_prop [referenceDensityCauchyHeatProfile, momentumNorm]
  have hfae : AEStronglyMeasurable f (μ.prod (volume.prod volume)) :=
    hfmeas.aestronglyMeasurable
  have hsections : ∀ᵐ q ∂(volume.prod volume),
      Integrable (fun s : ℝ => f (s, q)) μ := by
    filter_upwards [] with q
    by_cases hq : q = (0, 0)
    · have hz : (fun s : ℝ => f (s, q)) = fun _ => 0 := by
        funext s
        simp [f, hq, referenceDensityCauchyHeatProfile]
      rw [hz]
      exact integrable_zero ℝ ℂ μ
    · have hr : 0 < momentumNorm q := by
        by_contra hn
        have hzero : momentumNorm q = 0 := le_antisymm (le_of_not_gt hn)
          (momentumNorm_nonneg q)
        have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
          dsimp [momentumNorm] at hzero
          have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
          nlinarith
        have h₁ : q.1 = 0 := by nlinarith [sq_nonneg q.2]
        have h₂ : q.2 = 0 := by nlinarith [sq_nonneg q.1]
        exact hq (Prod.ext h₁ h₂)
      have hweight : Integrable (fun s : ℝ =>
          Real.exp (-(momentumNorm q ^ 2 / (4 * s))) / s ^ 2) μ := by
        exact (referenceDensityCauchyHeatWeight_integrable (momentumNorm q) hr).integrable
      have hnormintegrable : Integrable (fun s : ℝ => ‖f (s, q)‖) μ := by
        have heq : (fun s : ℝ => ‖f (s, q)‖) = fun s =>
            (‖ψ q‖ * (momentumNorm q / (8 * Real.pi))) *
              (Real.exp (-(momentumNorm q ^ 2 / (4 * s))) / s ^ 2) := by
          funext s
          simp only [f, norm_mul, referenceDensityCauchyHeatProfile_norm]
          ring
        rw [heq]
        exact hweight.const_mul (‖ψ q‖ * (momentumNorm q / (8 * Real.pi)))
      have hsectionMeas : AEStronglyMeasurable (fun s : ℝ => f (s, q)) μ := by
        exact (hfmeas.comp measurable_prodMk_right).aestronglyMeasurable
      exact (integrable_norm_iff hsectionMeas).mp hnormintegrable
  have hnormOuter : Integrable (fun q : ℝ × ℝ =>
      ∫ s : ℝ, ‖f (s, q)‖ ∂μ) (volume.prod volume) := by
    have hrecip := referenceDensityProductSchwartz_reciprocalMomentumNorm_integrable ψ
    have heq : (fun q : ℝ × ℝ => ∫ s : ℝ, ‖f (s, q)‖ ∂μ) =
        fun q => (1 / (2 * Real.pi)) * (‖ψ q‖ / momentumNorm q) := by
      funext q
      by_cases hq : q = (0, 0)
      · have hz : (fun s : ℝ => ‖f (s, q)‖) = fun _ => 0 := by
          funext s
          simp [f, hq, referenceDensityCauchyHeatProfile]
        rw [hz]
        have hnorm : momentumNorm q = 0 := by rw [hq]; simp [momentumNorm]
        simp [hnorm]
      · have hr : 0 < momentumNorm q := by
          by_contra hn
          have hzero : momentumNorm q = 0 := le_antisymm (le_of_not_gt hn)
            (momentumNorm_nonneg q)
          have hsum : q.1 ^ 2 + q.2 ^ 2 = 0 := by
            dsimp [momentumNorm] at hzero
            have hs := Real.sq_sqrt (show 0 ≤ q.1 ^ 2 + q.2 ^ 2 by positivity)
            nlinarith
          have h₁ : q.1 = 0 := by nlinarith [sq_nonneg q.2]
          have h₂ : q.2 = 0 := by nlinarith [sq_nonneg q.1]
          exact hq (Prod.ext h₁ h₂)
        have hnormEq (s : ℝ) : ‖f (s, q)‖ =
            (‖ψ q‖ * (momentumNorm q / (8 * Real.pi))) *
              (Real.exp (-(momentumNorm q ^ 2 / (4 * s))) / s ^ 2) := by
          simp only [f, norm_mul, referenceDensityCauchyHeatProfile_norm]
          ring
        have hweight := referenceDensityCauchy_heatTime_integral
          (momentumNorm q) hr
        calc
          (∫ s : ℝ, ‖f (s, q)‖ ∂μ) =
              (‖ψ q‖ * (momentumNorm q / (8 * Real.pi))) *
                ∫ s : ℝ in Ioi 0,
                  Real.exp (-(momentumNorm q ^ 2 / (4 * s))) / s ^ 2 := by
              rw [show (fun s : ℝ => ‖f (s, q)‖) = fun s =>
                  (‖ψ q‖ * (momentumNorm q / (8 * Real.pi))) *
                    (Real.exp (-(momentumNorm q ^ 2 / (4 * s))) / s ^ 2) by
                    funext s; exact hnormEq s]
              rw [integral_const_mul]
          _ = (1 / (2 * Real.pi)) * (‖ψ q‖ / momentumNorm q) := by
              rw [hweight]
              field_simp [hr.ne', Real.pi_ne_zero]
              ring
    rw [heq]
    exact hrecip.const_mul (1 / (2 * Real.pi))
  rw [integrable_prod_iff' hfae]
  exact ⟨hsections, hnormOuter⟩

/-- Exchanging the heat-time and spatial integrals gives the Schwartz pairing with the explicit
normalized planar Cauchy kernel. -/
theorem referenceDensityCauchy_spatialHeatPairing (chirality : Bool)
    (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    (∫ s : ℝ in Ioi 0, ∫ x : ℝ × ℝ,
      ψ x * referenceDensityCauchyHeatProfile chirality x s) =
      ∫ x : ℝ × ℝ,
        ψ x * ((-Complex.I / (2 * Real.pi : ℝ)) *
          (referenceDensityShellDispersion chirality x)⁻¹) := by
  let f : ℝ → (ℝ × ℝ) → ℂ := fun s x =>
    ψ x * referenceDensityCauchyHeatProfile chirality x s
  have hprod : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
    change Integrable (fun st : ℝ × (ℝ × ℝ) =>
      ψ st.2 * referenceDensityCauchyHeatProfile chirality st.2 st.1) _
    exact referenceDensityCauchySpatialHeatIntegrand_integrable chirality ψ
  calc
    (∫ s : ℝ in Ioi 0, ∫ x : ℝ × ℝ, f s x) =
        ∫ x : ℝ × ℝ, ∫ s : ℝ in Ioi 0, f s x := by
      exact integral_integral_swap hprod
    _ = ∫ x : ℝ × ℝ,
        ψ x * ((-Complex.I / (2 * Real.pi : ℝ)) *
          (referenceDensityShellDispersion chirality x)⁻¹) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [integral_const_mul]
      by_cases hx : x = (0, 0)
      · simp [f, referenceDensityCauchyHeatProfile, referenceDensityShellDispersion,
          referenceDensityDiracDispersion, hx]
      · rw [referenceDensityCauchy_heatProfile_integral chirality x hx]

/-! ### Spatial heat pairing

```lean
theorem referenceDensityCauchy_spatialHeatPairing (chirality : Bool)
    (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    (∫ s : ℝ in Ioi 0, ∫ x : ℝ × ℝ,
      ψ x * referenceDensityCauchyHeatProfile chirality x s) =
      ∫ x : ℝ × ℝ,
        ψ x * ((-Complex.I / (2 * Real.pi : ℝ)) *
          (referenceDensityShellDispersion chirality x)⁻¹)
```

- Chirality chooses the source chiral coordinate; `ψ` is an arbitrary Schwartz test.
- Conclusion exchanges the absolutely integrable heat-space pairing and evaluates the heat-time
  integral as the normalized reciprocal Dirac symbol, including its zero value at the origin.
 -/

/-! ### Product-space heat integrability

```lean
theorem referenceDensityCauchySpatialHeatIntegrand_integrable
    (chirality : Bool) (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    Integrable
      (fun st : ℝ × (ℝ × ℝ) =>
        ψ st.2 * referenceDensityCauchyHeatProfile chirality st.2 st.1)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume))
```

- Chirality and test: `chirality` chooses the chiral heat profile and `ψ` is Schwartz.
- Conclusion: the product-space integrand is integrable, by the explicit heat-time integral and
  the reciprocal-radius Schwartz estimate.
 -/

/-! ### Supporting statement — heat-profile norm formula

```lean
private theorem referenceDensityCauchyHeatProfile_norm
    (chirality : Bool) (x : ℝ × ℝ) (s : ℝ) :
    ‖referenceDensityCauchyHeatProfile chirality x s‖ =
      (momentumNorm x / (8 * Real.pi)) *
        (Real.exp (-(momentumNorm x ^ 2 / (4 * s))) / s ^ 2)
```

- Chirality and spatial point select the adapted chiral coordinate and its Euclidean radius.
- Heat time: `s` is any real parameter; the later pairing restricts it to positive times.
- Conclusion: the complex derivative-Gaussian factor has norm equal to radius times its scalar
  heat weight.
 -/

end TiltedIsing.Impl.RG
