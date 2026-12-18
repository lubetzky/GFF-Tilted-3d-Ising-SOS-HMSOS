-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
import TiltedIsing.Impl.RG.CoefficientRgTorusFirstStepSourceAnalytic
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Differentiating the moving finite connected coefficients on the source disc -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- All source dependence of the actual moving tuple coefficient is in
its original vertex factors. -/
theorem torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (U : Finset (Fin (2*d))) :
    torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base A U =
      (∏ j, torusFirstTreesInputSourceFactor A (p j)) *
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant
          (torusFirstTreesMovingSiteCovariance T y fast)
          (fun v => torusFirstTreesMovingSiteInput w y slow rB rW out
            (torusFirstTreesInputPattern (p v)) (base (p v)))) := by
  have h j :
      torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p j))
        (base (p j) * torusFirstTreesInputSourceFactor A (p j)) =
      torusFirstTreesInputSourceFactor A (p j) •
        torusFirstTreesMovingSiteInput w y slow rB rW out (torusFirstTreesInputPattern (p j)) (base (p j)) := by
    simp only [torusFirstTreesMovingSiteInput, torusFirstTreesMovingPairedInput, smul_smul]
    rw [mul_comm (base (p j))]
  simp only [torusFirstTreesMovingSiteTupleCoefficient, h, firstTreeCovarianceCumulant_smul_inputs,
    map_smul, smul_eq_mul]

private theorem movingSourceFactor_norm_le_saturated
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (A : RGTorusEdgeOrbit T → ℂ) (ρ : ℝ) (hρ : 0 ≤ ρ) (hA : ∀ e, ‖A e‖ ≤ ρ)
    (p : TorusFirstTreesInput T J) :
    ‖torusFirstTreesInputSourceFactor A p‖ ≤
      ‖torusFirstTreesInputSourceFactor (fun _ => (ρ : ℂ)) p‖ := by
  cases p with
  | inl P =>
    simp only [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro e _
    simp only [Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (hA e))
  | inr e =>
    simp only [torusFirstTreesInputSourceFactor]
    have h := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum (A e.val) 1
    refine (by simpa using h : ‖Complex.exp (A e.val) - 1‖ ≤ Real.exp ‖A e.val‖ - 1).trans ?_
    rw [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hρ))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (hA e.val)) _

/-- The whole closed source polydisc is dominated by the same
coefficient with every source set to the real saturation radius. -/
theorem torusFirstTrees_movingSiteTupleCoefficient_norm_le_saturated
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d r : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW ρ : ℝ) (hρ : 0 ≤ ρ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T J) (base : TorusFirstTreesInput T J → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ) (hA : ∀ e, ‖A e‖ ≤ ρ) (U : Finset (Fin (2*d))) :
    ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base A U‖ ≤
      ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base (fun _ => (ρ : ℂ)) U‖ := by
  simp only [torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct, norm_mul, norm_prod]
  exact mul_le_mul_of_nonneg_right
    (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ =>
      movingSourceFactor_norm_le_saturated _ ρ hρ hA (p j)) (norm_nonneg _)

/-- The joint footprint majorant pays the saturated connected series
at each fixed output which contains the pinned site. -/
theorem torusFirstTrees_movingSaturatedCoordinate_summable_of_reservedMass
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW s η ρ : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T J → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2*d))) (hU : out.symm root ∈ U)
    (hM : torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root ≠ ⊤) :
    Summable (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J) =>
      ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
        (fun _ => (ρ : ℂ)) U / ((i.1+1).factorial : ℂ)‖) := by
  let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T J)
  let Γ := rgPeriodLattice T.basis
  let ell : Finset (QuotientHexVertex Γ) → ℝ := torusFirstTreesQuotientTreeLength Γ Prod.fst
  let support := torusFirstTreesInputSupport (T := T) (F := J)
  let a (i : I) (V : Finset (Fin (2*d))) := ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow
    rB rW out i.2 base (fun _ => (ρ : ℂ)) V‖
  let weight (i : I) (V : Finset (Fin (2*d))) := if out.symm root ∈ V then
    ENNReal.ofReal (a i V * Real.exp (s * ell ((Finset.univ.biUnion (fun j => support (i.2 j))) ∪ V.image out)))
    else 0
  have hsum : (∑' i : I, ENNReal.ofReal ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW
      out i.2 base (fun _ => (ρ : ℂ)) U / ((i.1+1).factorial : ℂ)‖) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hM (ENNReal.tsum_le_tsum fun i => ?_)
    rw [norm_div, Complex.norm_natCast, ENNReal.ofReal_div_of_pos
      (by exact_mod_cast Nat.factorial_pos (i.1+1)), ENNReal.ofReal_natCast]
    apply ENNReal.div_le_div_right
    let S := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U.image out
    have hx : ENNReal.ofReal (a i U) ≤ weight i U := by
      dsimp only [weight]
      rw [ite_eq_left hU]
      apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp
        (mul_nonneg hs (torusFirstTrees_quotientTreeLength_nonneg Γ Prod.fst S)))
    have hy : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (η * ∑ j, ((support (i.2 j)).card : ℝ))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp
        (mul_nonneg hη (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)))
    refine (hx.trans (Finset.single_le_sum (f := weight i) (fun _ _ => bot_le) (Finset.mem_univ U))).trans ?_
    exact le_mul_of_one_le_left bot_le hy
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hsum

/-- For the actual moving finite covariance, a finite reserved mass
permits differentiation of the whole connected coefficient series.
This uses the original ordered tuples and divides by their logarithmic
factorials before summing (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_movingCoordinate_hasSum_deriv_of_reservedMass
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW s η ρ : ℝ) (hs : 0 ≤ s) (hη : 0 ≤ η) (hρ : 0 < ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T J → ℂ)
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2*d))) (hU : out.symm root ∈ U)
    (a : RGTorusEdgeOrbit T → ℂ) (ha : ∀ e, ‖a e‖ ≤ 1)
    (hM : torusFirstTreesMovingFullFootprintRootedMass w y fast slow rB rW s η ρ out base root ≠ ⊤) :
    let I := FirstTreeInputTupleIndex (TorusFirstTreesInput T J)
    let term (i : I) (z : ℂ) :=
      torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base
        (fun e => z * a e) U / ((i.1+1).factorial : ℂ)
    HasSum (fun i => deriv (term i) 0) (deriv (fun z => ∑' i, term i z) 0) := by
  intro I term
  have hsat := torusFirstTrees_movingSaturatedCoordinate_summable_of_reservedMass w y fast slow
    rB rW s η ρ hs hη out base root U hU hM
  refine Complex.hasSum_deriv_of_summable_norm hsat ?_ Metric.isOpen_ball ?_ (Metric.mem_ball_self hρ)
  · intro i
    apply Differentiable.differentiableOn
    simp only [term, torusFirstTrees_movingSiteTupleCoefficient_eq_sourceProduct]
    have hfac (j : Fin (i.1+1)) :
      Differentiable ℂ (fun t : ℂ => torusFirstTreesInputSourceFactor (fun e => t * a e) (i.2 j)) :=
      torusFirstTreesInputSourceFactor_directional_differentiable a (i.2 j)
    fun_prop
  · intro i t ht
    have ht' : ‖t‖ ≤ ρ := (show ‖t‖ < ρ by simpa only [Metric.mem_ball, dist_zero_right] using ht).le
    have hA (e : RGTorusEdgeOrbit T) : ‖t * a e‖ ≤ ρ := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (ha e)).trans ht'
    simp only [term, norm_div]
    exact div_le_div_of_nonneg_right (torusFirstTrees_movingSiteTupleCoefficient_norm_le_saturated
      w y fast slow rB rW ρ hρ.le out i.2 base (fun e => t * a e) hA U) (norm_nonneg _)

end TiltedIsing.Impl.RG
