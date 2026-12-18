-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Testing products of incoming coefficient measures in the planar limit -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- Fixed-arity coefficient products converge in variation when each
incoming coefficient converges in variation on its pinned chart. -/
theorem referencePlanar_coefficientProduct_variation_tendsto
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (T : ℕ → ∀ i, VectorMeasure (X i) ℂ) [∀ k i, IsFiniteMeasure (T k i).variation]
    (P : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (P i).variation]
    (hv : ∀ i, Tendsto (fun k => (T k i - P i).variation univ) atTop (𝓝 0)) :
    Tendsto (fun k => (referenceUV_coefficientProduct (T k) -
      referenceUV_coefficientProduct P).variation univ) atTop (𝓝 0) := by
  classical
  let R (k : ℕ) (i j : Fin n) := if j = i then T k j - P j else if j < i then T k j else P j
  haveI hR (k : ℕ) (i j : Fin n) : IsFiniteMeasure (R k i j).variation := by
    unfold R
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  let B (i : Fin n) := (P i).variation univ + 1
  have hB (i : Fin n) : B i ≠ ∞ := ENNReal.add_ne_top.2 ⟨measure_ne_top _ _, ENNReal.one_ne_top⟩
  have hBound : ∀ᶠ k in atTop, ∀ i, (T k i).variation univ ≤ B i := by
    rw [Filter.eventually_all]
    intro i
    filter_upwards [(hv i).eventually (Iio_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))] with k hk
    have he : T k i = P i + (T k i - P i) := by abel
    have hle : (T k i).variation ≤ (P i).variation + (T k i - P i).variation := by
      rw [he] at ⊢
      simpa only [add_sub_cancel_left] using
        (VectorMeasure.variation_add_le (μ := P i) (ν := T k i - P i))
    exact (hle univ).trans (by rw [Measure.add_apply]; exact add_le_add le_rfl hk.le)
  let M (i : Fin n) := ∏ j ∈ Finset.univ.erase i, B j
  have hM (i : Fin n) : M i ≠ ∞ :=
    ENNReal.prod_ne_top (fun j _ => hB j)
  have ht : Tendsto (fun k => ∑ i, M i * (T k i - P i).variation univ) atTop (𝓝 0) := by
    have hi (i : Fin n) : Tendsto (fun k => M i * (T k i - P i).variation univ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hv i) (a := M i) (Or.inr (hM i))
    have hs := tendsto_finsetSum Finset.univ (fun i _ => hi i)
    rwa [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hBound] with k hk
  rw [referenceUV_coefficientProduct_sub_eq_sum (T k) P]
  have hs := Measure.le_iff'.mp (VectorMeasure.variation_finsetSum_le Finset.univ
    (fun i => referenceUV_coefficientProduct (R k i))) univ
  simp only [Measure.coe_finsetSum, Finset.sum_apply] at hs
  refine hs.trans ?_
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ Measure.pi (fun j => (R k i j).variation) univ :=
      referenceUV_coefficientProduct_variation_le (R k i) univ
    _ = (∏ j ∈ Finset.univ.erase i, (R k i j).variation univ) *
        (T k i - P i).variation univ := by
      rw [Measure.pi_univ, ← Finset.prod_erase_mul Finset.univ (fun j => (R k i j).variation univ)
        (Finset.mem_univ i)]
      simp only [R, ite_true]
    _ ≤ M i * (T k i - P i).variation univ := by
      apply mul_le_mul' _ le_rfl
      apply Finset.prod_le_prod
      intro j hj
      have hji := (Finset.mem_erase.mp hj).1
      simp only [R, if_neg hji]
      split
      · exact hk j
      · exact le_self_add

/-- Pointwise convergence of uniformly bounded pinned readouts
passes to their pairings with the varying products of incoming
coefficients. The test bound is required only eventually in the side. -/
theorem referencePlanar_historyProduct_pair_tendsto_of_variation
    {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (T : ℕ → ∀ i, VectorMeasure (X i) ℂ) [∀ k i, IsFiniteMeasure (T k i).variation]
    (P : ∀ i, VectorMeasure (X i) ℂ) [∀ i, IsFiniteMeasure (P i).variation]
    (hv : ∀ i, Tendsto (fun k => (T k i - P i).variation univ) atTop (𝓝 0))
    (F : ℕ → (∀ i, X i) → ℂ) (G : (∀ i, X i) → ℂ)
    (hF : ∀ᶠ k in atTop, Measurable (F k))
    (B : ℝ) (hB : ∀ᶠ k in atTop, ∀ x, ‖F k x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun k => F k x) atTop (𝓝 (G x))) :
    let mul := ContinuousLinearMap.mul ℝ ℂ
    Tendsto (fun k => ∫ᵛ x, F k x ∂[mul; referenceUV_coefficientProduct (T k)])
      atTop (𝓝 (∫ᵛ x, G x ∂[mul; referenceUV_coefficientProduct P])) := by
  intro mul
  let ν (k : ℕ) := referenceUV_coefficientProduct (T k)
  let μ := referenceUV_coefficientProduct P
  have : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite _
  have hterm : Tendsto (fun k => ∫ᵛ x, F k x ∂[mul; μ])
      atTop (𝓝 (∫ᵛ x, G x ∂[mul; μ])) :=
    VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => B)
      (hF.mono fun _ hk => hk.aestronglyMeasurable)
      (hB.mono fun _ hk => Eventually.of_forall hk) (integrable_const _)
      (Eventually.of_forall hlim)
  have hv' := referencePlanar_coefficientProduct_variation_tendsto T P hv
  have he : Tendsto (fun k => (∫ᵛ x, F k x ∂[mul; ν k]) -
      ∫ᵛ x, F k x ∂[mul; μ]) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have hbound : Tendsto (fun k => ENNReal.ofReal B * (ν k - μ).variation univ) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B) hv' (Or.inr ENNReal.ofReal_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hF, hB] with k hm hb
    have : IsFiniteMeasure (ν k).variation := referenceUV_coefficientProduct_finite _
    have hInt (ρ : VectorMeasure (∀ i, X i) ℂ) [IsFiniteMeasure ρ.variation] :
        ρ.Integrable (F k) :=
      Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hb)
    have hm' : ‖mul‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    rw [← VectorMeasure.integral_sub_vectorMeasure (hInt (ν k)) (hInt μ)]
    calc
      _ ≤ ‖mul‖ₑ * ∫⁻ x, ‖F k x‖ₑ ∂(ν k - μ).variation :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ x, ‖F k x‖ₑ ∂(ν k - μ).variation := mul_le_of_le_one_left' hm'
      _ ≤ ∫⁻ _ : (∀ i, X i), ENNReal.ofReal B ∂(ν k - μ).variation :=
        lintegral_mono fun x => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hb x)
      _ = _ := by rw [lintegral_const]
  simpa only [zero_add, sub_add_cancel] using he.add hterm

end TiltedIsing.Impl.RG
