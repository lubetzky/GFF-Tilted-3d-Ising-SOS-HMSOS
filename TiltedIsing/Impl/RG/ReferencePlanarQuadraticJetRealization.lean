-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetTransport
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
import Mathlib.Tactic

/-! # The quadratic remainder as four second-derivative coefficient measures -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- For a pinned quadratic coefficient, subtract the constant and linear
Taylor readouts, then put the remainder on the two derivative labels
of the displaced field. The four coefficient measures are independent
of the test; the equality is on the lifted displacement chart. -/
theorem referencePlanar_p115_quadraticRemainder_eq_jetPairings
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation] (u : X → ℝ × ℝ) (hu : Measurable u)
    (hu₂ : Integrable (fun x => ‖u x‖^2) μ.variation)
    (F : (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 2 F)
    (K : ℝ) (hK : ∀ y, ‖iteratedFDeriv ℝ 2 F y‖ ≤ K) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let e : Fin 2 → ℝ × ℝ := ![(1,0), (0,1)]
    let c (z : ℝ × ℝ) : Fin 2 → ℝ := ![z.1, z.2]
    let G (i j : Fin 2) (y : ℝ × ℝ) :=
      iteratedFDeriv ℝ 2 F y ![e i, e j]
    (∫ᵛ x, (F (u x) - F 0 - fderiv ℝ F 0 (u x)) ∂[B; μ]) =
      ∑ i, ∑ j, ∫ᵛ y, G i j y ∂[B; referencePlanar_p115_taylorJetMeasure 1 μ u
        (fun x => c (u x) i * c (u x) j)] := by
  intro B e c G
  let m (i j : Fin 2) (x : X) := c (u x) i * c (u x) j
  let interval := (volume : Measure ℝ).restrict (Ioc 0 1)
  let g (i j : Fin 2) (p : X × ℝ) := (1-p.2) • G i j (p.2 • u p.1)
  let J (i j : Fin 2) (x : X) := ∫ t, g i j (x,t) ∂interval
  have he (i : Fin 2) : ‖e i‖ = 1 := by
    fin_cases i <;> norm_num [e, Prod.norm_def]
  have hc (x : X) (i : Fin 2) : ‖c (u x) i‖ ≤ ‖u x‖ := by
    fin_cases i
    · exact norm_fst_le (u x)
    · exact norm_snd_le (u x)
  have hcm (i : Fin 2) : Measurable (fun x => c (u x) i) := by
    fin_cases i
    · exact hu.fst
    · exact hu.snd
  have hm (i j : Fin 2) : Measurable (m i j) := (hcm i).mul (hcm j)
  have hmi (i j : Fin 2) : Integrable (m i j) μ.variation := by
    refine hu₂.mono' (hm i j).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [show m i j x = c (u x) i * c (u x) j from rfl, norm_mul, pow_two]
    exact mul_le_mul (hc x i) (hc x j) (norm_nonneg _) (norm_nonneg _)
  have hGc (i j : Fin 2) : Continuous (G i j) :=
    (continuous_eval_const ![e i, e j]).comp hF.continuous_iteratedFDeriv'
  have hG (i j : Fin 2) (y : ℝ × ℝ) : ‖G i j y‖ ≤ K := by
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    rw [Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, he, mul_one]
    exact hK y
  have hg (i j : Fin 2) : Measurable (g i j) :=
    (measurable_const.sub measurable_snd).smul ((hGc i j).measurable.comp
      (measurable_snd.smul (hu.comp measurable_fst)))
  have hgb (i j : Fin 2) (x : X) :
      ∀ᵐ t ∂interval, ‖g i j (x,t)‖ ≤ K := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    change t ∈ Ioc (0 : ℝ) 1 at ht
    rw [show g i j (x,t) = (1-t) • G i j (t • u x) from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])).trans (hG i j _)
  have hJi (i j : Fin 2) : μ.Integrable (fun x => m i j x • J i j x) := by
    have hJm : StronglyMeasurable (J i j) := (hg i j).stronglyMeasurable.integral_prod_right'
    refine ((hmi i j).norm.mul_const K).mono'
      ((hm i j).aestronglyMeasurable.smul hJm.aestronglyMeasurable) ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hJ := norm_integral_le_of_norm_le_const (hgb i j x)
    simpa [J, interval, measureReal_def] using hJ
  have hbasis (z : ℝ × ℝ) : ∑ i, c z i • e i = z := by
    simp [Fin.sum_univ_two, c, e]
  have htwo (y z : ℝ × ℝ) :
      iteratedFDeriv ℝ 2 F y (fun _ => z) =
        ∑ i, ∑ j, (c z i * c z j) • G i j y := by
    let H := fderiv ℝ (fderiv ℝ F) y
    have hGi (i j : Fin 2) : G i j y = H (e i) (e j) := by
      unfold G
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [iteratedFDeriv_two_apply]
    change H z z = _
    rw [show H z z = H (∑ i, c z i • e i) (∑ i, c z i • e i) by rw [hbasis]]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply, Finset.smul_sum, smul_smul, hGi]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm]
  have hpoint (x : X) :
      F (u x) - F 0 - fderiv ℝ F 0 (u x) = ∑ i, ∑ j, m i j x • J i j x := by
    have ht := referenceUV_bubbleTaylor F hF 0 (-u x)
    simp only [sub_neg_eq_add, zero_add, neg_neg, smul_neg, sub_neg_eq_add] at ht
    rw [ht]
    simp only [htwo, Finset.smul_sum, smul_smul]
    have hterm (i j : Fin 2) : Integrable (fun t : ℝ => m i j x • g i j (x,t)) interval := by
      have hg' : Measurable (fun t : ℝ => g i j (x,t)) :=
        (hg i j).comp (measurable_const.prodMk measurable_id)
      have hgm : Measurable (fun t : ℝ => m i j x • g i j (x,t)) := by fun_prop
      refine Integrable.of_bound hgm.aestronglyMeasurable (‖m i j x‖ * K) ?_
      filter_upwards [hgb i j x] with t ht
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    change (∫ t, ∑ i, ∑ j, ((1-t) * m i j x) • G i j (t • u x) ∂interval) = _
    have hf (t : ℝ) : (∑ i, ∑ j, ((1-t) * m i j x) • G i j (t • u x)) =
        ∑ i, ∑ j, m i j x • g i j (x,t) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_comm, ← smul_smul]
    simp_rw [hf]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hterm i j)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_smul (m i j x) _
  simp_rw [hpoint]
  rw [VectorMeasure.integral_finsetSum _
    (fun i _ => VectorMeasure.Integrable.fun_finsetSum _ (fun j _ => hJi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [VectorMeasure.integral_finsetSum _ (fun j _ => hJi i j)]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [pow_one] using (referencePlanar_p115_taylorJetMeasure_pair 1 μ u hu (m i j) (hm i j)
    (hmi i j) (G i j) (hGc i j).measurable K (hG i j)).symm

end TiltedIsing.Impl.RG
