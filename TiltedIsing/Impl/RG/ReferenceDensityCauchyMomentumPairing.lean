-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCauchySchwartzIntegrability
import TiltedIsing.Impl.RG.ReferenceDensityCauchySubordination
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# Momentum-side heat pairing for the planar Cauchy kernel

The heat representation of the reciprocal chiral symbol is absolutely integrable after pairing
with a Schwartz function. This is the Fourier-side Fubini step in the Cauchy-kernel identification
(§5.7.3 [`sec:height-gaussianity`]).
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The paired heat representation of the conjugate chiral momentum symbol. -/
noncomputable def referenceDensityCauchyMomentumHeatIntegrand (chirality : Bool)
    (ψ : SchwartzMap (ℝ × ℝ) ℂ) (sq : ℝ × (ℝ × ℝ)) : ℂ :=
  ψ sq.2 * (star (referenceDensityShellDispersion chirality sq.2) *
    Complex.exp (-(sq.1 : ℂ) * (momentumNorm sq.2 : ℂ) ^ 2))

/-- The momentum-time heat integrand is absolutely integrable for a Schwartz test. Its integrated
absolute value is the reciprocal-radius Schwartz majorant. -/
theorem referenceDensityCauchyMomentumHeatIntegrand_integrable
    (chirality : Bool) (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    Integrable (referenceDensityCauchyMomentumHeatIntegrand chirality ψ)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
  let f : ℝ × (ℝ × ℝ) → ℂ := referenceDensityCauchyMomentumHeatIntegrand chirality ψ
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have hfmeas : Measurable f := by
    change Measurable (fun sq : ℝ × (ℝ × ℝ) =>
      ψ sq.2 * (star (referenceDensityShellDispersion chirality sq.2) *
        Complex.exp (-(sq.1 : ℂ) * (momentumNorm sq.2 : ℂ) ^ 2)))
    fun_prop [referenceDensityShellDispersion, referenceDensityDiracDispersion, momentumNorm]
  have hfae : AEStronglyMeasurable f (μ.prod (volume.prod volume)) :=
    hfmeas.aestronglyMeasurable
  have hsections : ∀ᵐ q ∂(volume.prod volume), Integrable (fun s : ℝ => f (s, q)) μ := by
    filter_upwards [] with q
    by_cases hq : q = (0, 0)
    · have hz : (fun s : ℝ => f (s, q)) = fun _ => 0 := by
        funext s
        simp [f, referenceDensityCauchyMomentumHeatIntegrand, hq,
          referenceDensityShellDispersion, referenceDensityDiracDispersion]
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
      have hweight : Integrable (fun s : ℝ => Real.exp (-(s * momentumNorm q ^ 2))) μ := by
        have ha : -(momentumNorm q ^ 2) < 0 :=
          neg_neg_of_pos (sq_pos_of_pos hr)
        have heq : (fun s : ℝ => Real.exp (-(s * momentumNorm q ^ 2))) =
            fun s => Real.exp (-(momentumNorm q ^ 2) * s) := by
          funext s
          congr 1
          ring
        rw [heq]
        exact (integrableOn_exp_mul_Ioi ha 0).integrable
      have hnormEq (s : ℝ) : ‖f (s, q)‖ =
          (‖ψ q‖ * momentumNorm q) * Real.exp (-(s * momentumNorm q ^ 2)) := by
        simp [f, referenceDensityCauchyMomentumHeatIntegrand, norm_mul,
          norm_star, referenceDensityShellDispersion_norm, Complex.norm_exp]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        ring
      have hnormintegrable : Integrable (fun s : ℝ => ‖f (s, q)‖) μ := by
        have heq : (fun s : ℝ => ‖f (s, q)‖) = fun s =>
            (‖ψ q‖ * momentumNorm q) * Real.exp (-(s * momentumNorm q ^ 2)) := by
          funext s
          exact hnormEq s
        rw [heq]
        exact hweight.const_mul (‖ψ q‖ * momentumNorm q)
      have hsectionMeas : AEStronglyMeasurable (fun s : ℝ => f (s, q)) μ := by
        exact (hfmeas.comp measurable_prodMk_right).aestronglyMeasurable
      exact (integrable_norm_iff hsectionMeas).mp hnormintegrable
  have hnormOuter : Integrable (fun q : ℝ × ℝ =>
      ∫ s : ℝ, ‖f (s, q)‖ ∂μ) (volume.prod volume) := by
    have hrecip := referenceDensityProductSchwartz_reciprocalMomentumNorm_integrable ψ
    have heq : (fun q : ℝ × ℝ => ∫ s : ℝ, ‖f (s, q)‖ ∂μ) =
        fun q => ‖ψ q‖ / momentumNorm q := by
      funext q
      by_cases hq : q = (0, 0)
      · have hz : (fun s : ℝ => ‖f (s, q)‖) = fun _ => 0 := by
          funext s
          simp [f, referenceDensityCauchyMomentumHeatIntegrand, hq,
            referenceDensityShellDispersion, referenceDensityDiracDispersion]
        rw [hz]
        simp [hq, momentumNorm]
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
        have hheat : (∫ s : ℝ in Ioi 0,
            Real.exp (-(s * momentumNorm q ^ 2))) = 1 / momentumNorm q ^ 2 := by
          have harg : (fun s : ℝ => Real.exp (-(s * momentumNorm q ^ 2))) =
              fun s => Real.exp (-(momentumNorm q ^ 2) * s) := by
            funext s
            congr 1
            ring
          have ha : -(momentumNorm q ^ 2) < 0 :=
            neg_neg_of_pos (sq_pos_of_pos hr)
          rw [harg, integral_exp_mul_Ioi ha 0]
          simp [hr.ne']
        have hnormEq (s : ℝ) : ‖f (s, q)‖ =
            (‖ψ q‖ * momentumNorm q) * Real.exp (-(s * momentumNorm q ^ 2)) := by
          simp [f, referenceDensityCauchyMomentumHeatIntegrand, norm_mul,
            norm_star, referenceDensityShellDispersion_norm, Complex.norm_exp]
          rw [← Complex.ofReal_pow, Complex.ofReal_re]
          ring
        calc
          (∫ s : ℝ, ‖f (s, q)‖ ∂μ) =
              (‖ψ q‖ * momentumNorm q) *
                ∫ s : ℝ in Ioi 0, Real.exp (-(s * momentumNorm q ^ 2)) := by
              rw [show (fun s : ℝ => ‖f (s, q)‖) = fun s =>
                  (‖ψ q‖ * momentumNorm q) * Real.exp (-(s * momentumNorm q ^ 2)) by
                    funext s; exact hnormEq s]
              rw [integral_const_mul]
          _ = ‖ψ q‖ / momentumNorm q := by
              rw [hheat]
              field_simp [hr.ne']
    rw [heq]
    exact hrecip
  rw [integrable_prod_iff' hfae]
  exact ⟨hsections, hnormOuter⟩

/-- Fubini evaluates the momentum-side heat-time representation as the reciprocal chiral
dispersion pairing. -/
theorem referenceDensityCauchy_momentumHeatPairing
    (chirality : Bool) (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    (∫ s : ℝ in Ioi 0, ∫ q : ℝ × ℝ,
      ψ q * (star (referenceDensityShellDispersion chirality q) *
        Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2))) =
      ∫ q : ℝ × ℝ, ψ q * (referenceDensityShellDispersion chirality q)⁻¹ := by
  let f : ℝ → (ℝ × ℝ) → ℂ := fun s q =>
    ψ q * (star (referenceDensityShellDispersion chirality q) *
      Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2))
  have hprod : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.prod volume)) := by
    change Integrable (referenceDensityCauchyMomentumHeatIntegrand chirality ψ) _
    exact referenceDensityCauchyMomentumHeatIntegrand_integrable chirality ψ
  calc
    (∫ s : ℝ in Ioi 0, ∫ q : ℝ × ℝ, f s q) =
        ∫ q : ℝ × ℝ, ∫ s : ℝ in Ioi 0, f s q := integral_integral_swap hprod
    _ = ∫ q : ℝ × ℝ,
        ψ q * (referenceDensityShellDispersion chirality q)⁻¹ := by
      apply integral_congr_ae
      filter_upwards with q
      rw [integral_const_mul]
      by_cases hq : q = (0, 0)
      · simp [f, hq, referenceDensityShellDispersion, referenceDensityDiracDispersion]
      · rw [referenceDensityShellDispersion_inv_eq_subordination chirality q hq]

/-! ### Momentum heat pairing

```lean
theorem referenceDensityCauchy_momentumHeatPairing
    (chirality : Bool) (ψ : SchwartzMap (ℝ × ℝ) ℂ) :
    (∫ s : ℝ in Ioi 0, ∫ q : ℝ × ℝ,
      ψ q * (star (referenceDensityShellDispersion chirality q) *
        Complex.exp (-(s : ℂ) * (momentumNorm q : ℂ) ^ 2))) =
      ∫ q : ℝ × ℝ, ψ q * (referenceDensityShellDispersion chirality q)⁻¹
```

- Chirality and test: `chirality` selects the Dirac symbol and `ψ` is Schwartz in momentum.
- Conclusion: the absolutely integrable heat-time pairing exchanges integrals and evaluates to
  the reciprocal-symbol pairing.
 -/

end TiltedIsing.Impl.RG
