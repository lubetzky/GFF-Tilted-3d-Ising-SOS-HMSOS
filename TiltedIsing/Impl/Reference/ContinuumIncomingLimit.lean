-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionProduct
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import TiltedIsing.Impl.RG.ReferenceUVContractionProductDifference
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation
import Mathlib.Tactic

/-! # Passing a signed receiving test through varying incoming measures -/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A uniformly bounded signed placement pairing passes to the plane
with incoming coefficients converging in total variation. The scalar
test may vary at the same time. Its pointwise limit is first tested
against the fixed plane coefficient, and the difference of incoming
measures pays only the uniform placement bound (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem tendsto_receivingIntegral_of_variation
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι} [l.IsCountablyGenerated]
    {μ : VectorMeasure X ℂ} [IsFiniteMeasure μ.variation]
    (ν : ι → VectorMeasure X ℂ) [∀ i, IsFiniteMeasure (ν i).variation]
    (hν : Tendsto (fun i => (ν i - μ).variation univ) l (𝓝 0))
    (F : ι → X → ℂ) (f : X → ℂ) (hF : ∀ᶠ i in l, Measurable (F i))
    {C : ℝ} (hC : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C)
    (hf : ∀ᵐ x ∂μ.variation, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => ∫ᵛ x, F i x ∂[ContinuousLinearMap.mul ℝ ℂ; ν i]) l
      (𝓝 (∫ᵛ x, f x ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hfixed := VectorMeasure.tendsto_integral_filter_of_norm_le_const (B := B)
    (hF.mono fun _ hi => hi.aestronglyMeasurable)
    ⟨C, hC.mono fun _ hi => ae_of_all _ hi⟩ hf
  have hvar : Tendsto (fun i => (ν i - μ).variation.real univ) l (𝓝 0) := by
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hν
  let diff (i : ι) := (∫ᵛ x, F i x ∂[B; ν i]) - (∫ᵛ x, F i x ∂[B; μ])
  have hdiff : Tendsto diff l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (by simpa only [mul_zero] using hvar.const_mul (C * ‖B‖))
    filter_upwards [hF, hC] with i hFi hCi
    have hInt (η : VectorMeasure X ℂ) [IsFiniteMeasure η.variation] : η.Integrable (F i) :=
      Integrable.of_bound hFi.aestronglyMeasurable C (ae_of_all _ hCi)
    have : IsFiniteMeasure (ν i - μ).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    unfold diff
    rw [← VectorMeasure.integral_sub_vectorMeasure (hInt (ν i)) (hInt μ)]
    exact VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hCi)
  simpa only [diff, sub_add_cancel, zero_add, B] using hdiff.add hfixed

/-- Total-variation convergence of the incoming blocks gives
total-variation convergence of their actual signed coefficient product.
The finite telescope keeps every other block on its original period or
plane value (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem tendsto_receivingCoefficientProduct_variation {ι : Type*} {l : Filter ι}
    {n : ℕ} {X : Fin n → Type*} [∀ j, MeasurableSpace (X j)]
    (μ : ∀ j, VectorMeasure (X j) ℂ) (ν : ι → ∀ j, VectorMeasure (X j) ℂ)
    [∀ j, IsFiniteMeasure (μ j).variation] [∀ i j, IsFiniteMeasure (ν i j).variation]
    (hν : ∀ j, Tendsto (fun i => (ν i j - μ j).variation univ) l (𝓝 0)) :
    Tendsto (fun i => (referenceUV_coefficientProduct (ν i) -
      referenceUV_coefficientProduct μ).variation univ) l (𝓝 0) := by
  let C (j : Fin n) := (μ j).variation univ + 1
  have hC (j : Fin n) : C j ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, by simp⟩
  let diff (i : ι) (j k : Fin n) :=
    if k = j then ν i k - μ k else if k < j then ν i k else μ k
  have hfin (i : ι) (j k : Fin n) : IsFiniteMeasure (diff i j k).variation := by
    unfold diff
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  let b (i : ι) (j k : Fin n) := if k = j then (ν i k - μ k).variation univ else C k
  have hb (j : Fin n) : Tendsto (fun i => ∏ k, b i j k) l (𝓝 0) := by
    let v (k : Fin n) : ℝ≥0∞ := if k = j then 0 else C k
    have h₀ : (∏ k, v k) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by simp [v])
    rw [← h₀]
    apply ENNReal.tendsto_finsetProd_of_ne_top Finset.univ
    · intro k _
      by_cases he : k = j
      · simpa [b, v, he] using hν j
      · simpa [b, v, he] using (tendsto_const_nhds : Tendsto (fun _ : ι => C k) l (𝓝 (C k)))
    · intro k _
      by_cases he : k = j <;> simp [v, he, hC]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_finsetSum Finset.univ (fun j _ => hb j))
    (Eventually.of_forall fun _ => zero_le) ?_
  have hm : ∀ᶠ i in l, ∀ k, (ν i k).variation univ ≤ C k := by
    apply eventually_all.mpr
    intro k
    filter_upwards [(hν k).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with i hi
    have hle := Measure.le_iff.mp (VectorMeasure.variation_add_le (μ := ν i k - μ k)
      (ν := μ k)) univ MeasurableSet.univ
    rw [sub_add_cancel, Measure.add_apply] at hle
    have hi' : (ν i k - μ k).variation univ < 1 := hi
    calc
      _ ≤ (ν i k - μ k).variation univ + (μ k).variation univ := hle
      _ ≤ 1 + (μ k).variation univ := add_le_add hi'.le le_rfl
      _ = C k := add_comm _ _
  filter_upwards [hm] with i hi
  rw [referenceUV_coefficientProduct_sub_eq_sum]
  refine (Measure.le_iff.mp (VectorMeasure.variation_finsetSum_le Finset.univ
    (fun j => referenceUV_coefficientProduct (diff i j))) univ MeasurableSet.univ).trans ?_
  simp only [Measure.finsetSum_apply]
  apply Finset.sum_le_sum
  intro j _
  refine (Measure.le_iff.mp (referenceUV_coefficientProduct_variation_le (diff i j))
    univ MeasurableSet.univ).trans ?_
  rw [Measure.pi_univ]
  apply Finset.prod_le_prod
  intro k _
  by_cases h : k = j
  · subst k
    simp [diff, b]
  · simp only [diff, b, h, ite_false]
    split
    · exact hi k
    · exact le_add_of_nonneg_right zero_le_one

end TiltedIsing.Impl.Reference.Packet7R1
