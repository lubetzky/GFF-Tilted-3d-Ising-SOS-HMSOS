-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTorusFirstStepSourceAnalytic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # The scale-zero marked coefficient of the finite connected interaction -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge
open scoped ENNReal FirstSourceGaussianBanach

/-- The derivative of a physical ultraviolet input's source multiplier at zero
is the sum of the source direction over its edges. On the bare-source branch
the subtraction of one removes its constant but leaves this same derivative
(§5.2 [`sec:grassmann-input`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTreesInputSourceFactor_hasDerivAt_zero
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (a : RGTorusEdgeOrbit T → ℂ) (p : TorusFirstTreesInput T F) :
    HasDerivAt (fun t : ℂ => torusFirstTreesInputSourceFactor (fun e => t * a e) p)
      (∑ e ∈ torusFirstTreesInputSourceEdges p, a e) 0 := by
  classical
  have hexp (e : RGTorusEdgeOrbit T) :
      HasDerivAt (fun t : ℂ => Complex.exp (t * a e)) (a e) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (a e)).cexp
  cases p with
  | inl P =>
    simpa [torusFirstTreesInputSourceFactor, torusFirstTreesInputSourceEdges,
      rgTorusPatternSourceMultiplier] using
      (HasDerivAt.fun_finsetProd (u := P.val) fun e _ => hexp e)
  | inr e =>
    simpa [torusFirstTreesInputSourceFactor, torusFirstTreesInputSourceEdges] using
      (hexp e.val).sub_const 1

/-- In a signed ultraviolet tuple, each derivative selects a single
marked input. The unmarked inputs keep their zero-source values, so a
bare-source input can occur only at the marked slot (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTreesActualSiteTupleCoefficient_hasDerivAt_zero
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (a : RGTorusEdgeOrbit T → ℂ) (b : Finset (Fin (2 * d))) :
    HasDerivAt (fun t : ℂ => torusFirstTreesActualSiteTupleCoefficient cut y c out p base
      (fun e => t * a e) b)
      ((∑ i : Fin r,
        (∏ j ∈ Finset.univ.erase i, torusFirstTreesInputSourceFactor 0 (p j)) *
          ∑ e ∈ torusFirstTreesInputSourceEdges (p i), a e) *
        torusFirstTreesBaseSiteTupleCoefficient cut y c out p base b) 0 := by
  classical
  simp only [torusFirstTrees_actualSiteTupleCoefficient_eq]
  have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun i (_ : i ∈ Finset.univ) => torusFirstTreesInputSourceFactor_hasDerivAt_zero a (p i))
  have hz : (fun e => (0 : ℂ) * a e) = 0 := funext fun e => zero_mul (a e)
  simpa only [hz, smul_eq_mul] using
    h.mul_const (torusFirstTreesBaseSiteTupleCoefficient cut y c out p base b)

set_option backward.isDefEq.respectTransparency false in
/-- On the same source disc as the actual ultraviolet log, its
nonempty coordinates have a single-mark signed expansion at scale
zero. Removing the vacuum scalar does not change these coordinates
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstStep_spatialInteraction_coordinate_derivative_hasSum_of_absoluteTaylor
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T F → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (b : Finset (Fin (2 * d))) (hb : b.Nonempty)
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
    let V t := W t - (monomialBasis d).coord ∅ (W t) • 1
    HasSum (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) =>
      ((∑ k : Fin (i.1 + 1),
          (∏ j ∈ Finset.univ.erase k, torusFirstTreesInputSourceFactor 0 (i.2 j)) *
            ∑ e ∈ torusFirstTreesInputSourceEdges (i.2 k), a e) *
          torusFirstTreesBaseSiteTupleCoefficient cut y c out i.2 base b) /
        ((i.1 + 1).factorial : ℂ))
      (deriv (fun t => (monomialBasis d).coord b (V t)) 0) := by
  classical
  intro X C W V
  let term (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) (t : ℂ) :=
    torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
      (fun e => t * a e) b / ((i.1 + 1).factorial : ℂ)
  have ht (t : ℂ) (ht : t ∈ Metric.ball 0 ρ) (e : RGTorusEdgeOrbit T) :
      ‖t * a e‖ ≤ ρ := by
    have ht' : ‖t‖ ≤ ρ := (by
      simpa only [Metric.mem_ball, dist_zero_right] using ht : ‖t‖ < ρ).le
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha e)).trans ht'
  have hsat := torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ.le out base
    (fun _ => (ρ : ℂ)) (fun _ => by simp [abs_of_nonneg hρ.le]) hfinite
  have hd (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F)) :
      DifferentiableOn ℂ (term i) (Metric.ball 0 ρ) := by
    apply Differentiable.differentiableOn
    simp only [term, torusFirstTrees_actualSiteTupleCoefficient_eq]
    have hfac (k : Fin (i.1 + 1)) :
        Differentiable ℂ (fun t : ℂ => torusFirstTreesInputSourceFactor
          (fun e => t * a e) (i.2 k)) :=
      torusFirstTreesInputSourceFactor_directional_differentiable a (i.2 k)
    fun_prop
  have hbound (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F))
      (t : ℂ) (h : t ∈ Metric.ball 0 ρ) :
      ‖term i t‖ ≤ ‖torusFirstTreesActualSiteTupleCoefficient cut y c out i.2 base
        (fun _ => (ρ : ℂ)) b / ((i.1 + 1).factorial : ℂ)‖ := by
    simp only [term, norm_div]
    exact div_le_div_of_nonneg_right
      (torusFirstTrees_actualSiteTupleCoefficient_norm_le_saturated
        cut y c ρ hρ.le out i.2 base (fun e => t * a e) (ht t h) b) (norm_nonneg _)
  have hzero : (0 : ℂ) ∈ Metric.ball 0 ρ := Metric.mem_ball_self hρ
  have hsum := Complex.hasSum_deriv_of_summable_norm (hsat.2.2 b).1 hd
    Metric.isOpen_ball hbound hzero
  have he : (fun t : ℂ => ∑' i, term i t) =ᶠ[nhds 0]
      fun t => (monomialBasis d).coord b (V t) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzero] with t h
    have hw := (torusFirstStep_spatialExpLog_of_absoluteTaylor cut y c ρ hρ.le out base
      (fun e => t * a e) (ht t h) hfinite).2.2 b |>.2
    have hz : (monomialBasis d).coord b (1 : Algebra d) = 0 := by
      rw [← monomialBasis_empty d]
      simp [hb.ne_empty]
    simpa only [V, map_sub, map_smul, hz, smul_zero, sub_zero] using hw.symm
  rw [he.deriv_eq] at hsum
  convert hsum using 1
  funext i
  exact ((torusFirstTreesActualSiteTupleCoefficient_hasDerivAt_zero cut y c out i.2
    base a b).div_const ((i.1 + 1).factorial : ℂ)).deriv.symm

end TiltedIsing.Impl.RG
