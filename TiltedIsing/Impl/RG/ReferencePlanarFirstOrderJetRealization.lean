-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # First-order Taylor coefficient measures for quartic localization -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The first-order remainder along a pinned configuration is a sum of
first-derivative pairings, one per displacement coordinate. The output
measures are independent of the test. In the quartic case the coordinates
belong to the unpinned external legs. -/
theorem referencePlanar_p115_firstOrderRemainder_eq_jetPairings_of_coordinates
    {X E I : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Fintype I]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (u : X → E) (hu : Measurable u)
    (e : I → E) (he : ∀ i, ‖e i‖ ≤ 1)
    (m : I → X → ℝ) (hm : ∀ i, Measurable (m i)) (hmi : ∀ i, Integrable (m i) μ.variation)
    (hcoords : ∀ x, ∑ i, m i x • e i = u x)
    (F : E → ℂ) (hF : ContDiff ℝ 1 F)
    (K : ℝ) (hK : ∀ y, ‖fderiv ℝ F y‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let G (i : I) (y : E) := fderiv ℝ F y (e i)
    (∫ᵛ x, (F (u x) - F 0) ∂[B; μ]) =
      ∑ i, ∫ᵛ y, G i y ∂[B; referencePlanar_p115_taylorJetMeasure 0 μ u (m i)] := by
  intro B G
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (i : I) (p : X × ℝ) := G i (p.2 • u p.1)
  let J (i : I) (x : X) := ∫ t, g i (x,t) ∂interval
  have hD : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
  have hGc (i : I) : Continuous (G i) := (continuous_eval_const (e i)).comp hD
  have hGb (i : I) (y : E) : ‖G i y‖ ≤ K :=
    ((fderiv ℝ F y).le_opNorm (e i)).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (he i)).trans (hK y))
  have hg (i : I) : Measurable (g i) :=
    (hGc i).measurable.comp (measurable_snd.smul (hu.comp measurable_fst))
  have hJi (i : I) : μ.Integrable (fun x => m i x • J i x) := by
    have hJm : StronglyMeasurable (J i) := (hg i).stronglyMeasurable.integral_prod_right'
    refine ((hmi i).norm.mul_const K).mono'
      ((hm i).aestronglyMeasurable.smul hJm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hJ := norm_integral_le_of_norm_le_const
      (μ := interval) (Filter.Eventually.of_forall fun t => hGb i (t • u x))
    simpa [J, g, interval, measureReal_def] using hJ
  have hpoint (x : X) : F (u x) - F 0 = ∑ i, m i x • J i x := by
    let f (t : ℝ) := F (t • u x)
    let d (t : ℝ) := fderiv ℝ F (t • u x) (u x)
    have hf (t : ℝ) : HasDerivAt f (d t) t := by
      have hφ : HasDerivAt (fun t : ℝ => t • u x) (u x) t := by
        simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const (u x)
      exact ((hF.differentiable (by norm_num) (t • u x)).hasFDerivAt.comp_hasDerivAt t hφ)
    have hd : Continuous d := (continuous_eval_const _).comp (hD.comp (by fun_prop))
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hf t) (hd.intervalIntegrable 0 1)
    rw [intervalIntegral.integral_of_le (by norm_num)] at H
    have hde (t : ℝ) : d t = ∑ i, m i x • g i (x,t) := by
      change fderiv ℝ F (t • u x) (u x) = _
      calc
        _ = fderiv ℝ F (t • u x) (∑ i, m i x • e i) :=
          congrArg (fderiv ℝ F (t • u x)) (hcoords x).symm
        _ = _ := by simp only [map_sum, map_smul, g, G]
    change (∫ t, d t ∂interval) = f 1 - f 0 at H
    have hterm (i : I) : Integrable (fun t : ℝ => m i x • g i (x,t)) interval := by
      have hg' : Measurable (fun t : ℝ => g i (x,t)) :=
        (hg i).comp (measurable_const.prodMk measurable_id)
      have hgm : Measurable (fun t : ℝ => m i x • g i (x,t)) := by fun_prop
      refine Integrable.of_bound hgm.aestronglyMeasurable (‖m i x‖ * K) ?_
      exact Filter.Eventually.of_forall fun t => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (hGb i _) (norm_nonneg _)
    rw [← show f 1 - f 0 = F (u x) - F 0 by simp [f], ← H]
    simp_rw [hde]
    rw [integral_finsetSum _ (fun i _ => hterm i)]
    apply Finset.sum_congr rfl
    intro i _
    exact integral_smul (m i x) _
  simp_rw [hpoint]
  rw [VectorMeasure.integral_finsetSum _ (fun i _ => hJi i)]
  apply Finset.sum_congr rfl
  intro i _
  simpa only [pow_zero, one_smul] using
    (referencePlanar_p115_taylorJetMeasure_pair 0 μ u hu (m i) (hm i)
      (hmi i) (G i) (hGc i).measurable K (hGb i)).symm

end TiltedIsing.Impl.RG
