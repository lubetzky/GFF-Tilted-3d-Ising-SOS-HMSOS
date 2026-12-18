-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialLog
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-! # Analyticity of the actual first-step spatial source coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge
open scoped ENNReal FirstSourceGaussianBanach

/-- The actual torus input, including the free-source difference, is
entire in a direction of the original logarithmic source
(§5.2 [`sec:grassmann-input`]; §5.5.1 [`sec:bulk-sources`]). -/
theorem torusFirstTreesInputSourceFactor_directional_differentiable
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (a : RGTorusEdgeOrbit T → ℂ) (p : TorusFirstTreesInput T F) :
    Differentiable ℂ (fun t : ℂ => torusFirstTreesInputSourceFactor (fun e => t * a e) p) := by
  cases p with
  | inl P =>
    change Differentiable ℂ (fun t : ℂ => rgTorusPatternSourceMultiplier P (fun e => t * a e))
    exact (rgTorusPatternSourceMultiplier_entire P).comp (differentiable_pi.mpr fun _ => by fun_prop)
  | inr e =>
    change Differentiable ℂ (fun t : ℂ => Complex.exp (t * a e.val) - 1)
    fun_prop

/-- A common absolute Taylor radius for the actual marked first step
gives holomorphic signed coefficients on every source direction of
supremum norm at most one. The majorant uses the saturated series
and includes the original logarithmic factorial (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]; §5.5.2 [`sec:finite-volume-sources`]). -/
theorem torusFirstTrees_siteTupleSeries_differentiableOn_of_saturated
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ)
    (b : Finset (Fin (2 * d))) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (hs : Summable (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) =>
      ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
        (fun _ => (ρ : ℂ)) b / ((i.1 + 1).factorial : ℂ)‖)) :
    DifferentiableOn ℂ (fun t : ℂ =>
      ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
          (fun e => t * a e) b / ((i.1 + 1).factorial : ℂ))
      (Metric.ball 0 ρ) := by
  refine Complex.differentiableOn_tsum_of_summable_norm hs ?_ Metric.isOpen_ball ?_
  · intro i
    apply Differentiable.differentiableOn
    simp only [torusFirstTrees_actualSiteTupleCoefficient_eq]
    have hfac (k : Fin (i.1 + 1)) :
        Differentiable ℂ (fun t : ℂ => torusFirstTreesInputSourceFactor
          (fun e => t * a e) (i.2 k)) :=
      torusFirstTreesInputSourceFactor_directional_differentiable a (i.2 k)
    fun_prop
  · intro i t ht
    simp only [norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated
      cut y c ρ hρ out i.2 base (fun e => t * a e) (fun e => ?_) b
    have ht' : ‖t‖ ≤ ρ := (by simpa only [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < ρ).le
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha e)).trans ht'

set_option backward.isDefEq.respectTransparency false in
/-- The actual torus first-step interaction with its vacuum removed is
holomorphic in the marked source direction. The absolute Taylor premise
is the same one that identifies the finite spatial log and the fast
Berezin integral (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_spatialInteraction_differentiableOn_of_absoluteTaylor
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (hfinite : (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ b : Finset (Fin (2 * d)), ENNReal.ofReal
        (torusFirstTreesSourceCoefficient i.2 m * ρ ^ (m.sum (fun _ k => k)) *
          ‖torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base b‖)) /
        ((i.1 + 1).factorial : ℝ≥0∞)) ≠ ⊤) :
    let X (t : ℂ) (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPhysicalSiteInput cut y
        (c / Real.sqrt cut.cutoff.d.1) (c * Real.sqrt cut.cutoff.d.1) out
        (torusFirstTreesInputPattern p)
        (base p * torusFirstTreesInputSourceFactor (fun e => t * a e) p)
    let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
    let W t := ∑' r, firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X t p)) r
    let V t := W t - grassmannScalarPart d (W t) • 1
    DifferentiableOn ℂ V (Metric.ball 0 ρ) ∧
      ∀ t ∈ Metric.ball 0 ρ, grassmannScalarPart d (V t) = 0 := by
  classical
  intro X C W V
  have hsource (t : ℂ) (ht : t ∈ Metric.ball (0 : ℂ) ρ) (e : RGTorusEdgeOrbit T) :
      ‖t * a e‖ ≤ ρ := by
    have ht' : ‖t‖ ≤ ρ := (by simpa only [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < ρ).le
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha e)).trans ht'
  have hsat := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ out base
    (fun _ => (ρ : ℂ)) (fun _ => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]) hfinite
  have hcoord (b : Finset (Fin (2 * d))) :
      DifferentiableOn ℂ (fun t => (monomialBasis d).coord b (W t)) (Metric.ball 0 ρ) := by
    apply (torusFirstTrees_siteTupleSeries_differentiableOn_of_saturated
      cut y c out base b hρ a ha (hsat.2.2 b).1).congr
    intro t ht
    have h := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ out base
      (fun e => t * a e) (hsource t ht) hfinite
    exact (h.2.2 b).2
  have hW : DifferentiableOn ℂ W (Metric.ball 0 ρ) := by
    have hsum : DifferentiableOn ℂ (fun t =>
        ∑ b : Finset (Fin (2 * d)), (monomialBasis d).coord b (W t) • monomialBasis d b)
        (Metric.ball 0 ρ) :=
      DifferentiableOn.fun_sum fun b _ => (hcoord b).smul_const (monomialBasis d b)
    exact hsum.congr fun t _ => ((monomialBasis d).sum_repr (W t)).symm
  refine ⟨hW.fun_sub ((hcoord ∅).smul_const 1), ?_⟩
  intro t ht
  exact (torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ out base
    (fun e => t * a e) (hsource t ht) hfinite).2.1

end TiltedIsing.Impl.RG
