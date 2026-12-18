-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import TiltedIsing.Impl.Reference.ContinuumReceivingMeasureSum
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # Weighted tests of the signed setwise occurrence sum -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference.Packet7R1

/-- If the variations of a signed coefficient series have a summable
moment against the norm of the test, the test interchanges with the
signed sum. This covers the unbounded Taylor moment tests as well as
the bounded Fourier phase. -/
theorem packet9RouteB_weightedOccurrenceSeries_hasSum_integral
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (hμ : (∑' n, (μ n).variation univ) ≠ ⊤)
    (F : X → ℂ) (hF : Measurable F)
    (hMoment : (∑' n, ∫⁻ x, ‖F x‖ₑ ∂(μ n).variation) ≠ ⊤) :
    HasSum (fun n => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ n])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_sumCoefficients μ hμ]) := by
  let ν := referenceUV_sumCoefficients μ hμ
  let P (N : ℕ) := ∑ n ∈ Finset.range N, μ n
  let B := ContinuousLinearMap.mul ℝ ℂ
  let w (x : X) := ‖F x‖ₑ
  let mass (n : ℕ) := ∫⁻ x, w x ∂(μ n).variation
  let test (v : VectorMeasure X ℂ) := ∫ᵛ x, F x ∂[B; v]
  have hInt (n : ℕ) : (μ n).Integrable F :=
    ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr
      ((ENNReal.le_tsum (f := mass) n).trans_lt (lt_top_iff_ne_top.mpr hMoment))⟩
  have hν : ν.Integrable F := by
    refine ⟨hF.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    change (∫⁻ x, w x ∂ν.variation) < ⊤
    refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le μ hμ) le_rfl).trans_lt ?_
    simpa only [lintegral_sum_measure] using (lt_top_iff_ne_top.mpr hMoment)
  have hNorm (n : ℕ) : ‖test (μ n)‖ₑ ≤ ‖B‖ₑ * mass n :=
    VectorMeasure.enorm_integral_le_lintegral_enorm
  have hs : Summable (fun n => test (μ n)) := by
    apply Summable.of_enorm
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hNorm)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top enorm_ne_top hMoment
  change HasSum (fun n => test (μ n)) (test ν)
  apply (hs.hasSum_iff_tendsto_nat).2
  have hTail : Tendsto (fun N => ‖B‖ₑ * (∑' n, mass (n+N))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul
      (ENNReal.tendsto_sum_nat_add mass hMoment) (a := ‖B‖ₑ) (Or.inr enorm_ne_top)
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hTail (fun _ => bot_le) ?_
  intro N
  have hP : (P N).Integrable F := VectorMeasure.Integrable.finsetSum_vectorMeasure
    (fun n _ => hInt n)
  have hSum : test (P N) = ∑ n ∈ Finset.range N, test (μ n) :=
    VectorMeasure.integral_finsetSum_vectorMeasure (fun n _ => hInt n)
  change ‖(∑ n ∈ Finset.range N, test (μ n)) - test ν‖ₑ ≤ _
  rw [← hSum]
  change ‖(∫ᵛ x, F x ∂[B; P N]) - (∫ᵛ x, F x ∂[B; ν])‖ₑ ≤ _
  rw [← VectorMeasure.integral_sub_vectorMeasure hP hν]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans (mul_le_mul' le_rfl ?_)
  rw [← VectorMeasure.variation_neg, neg_sub]
  exact receivingMeasureSum_weighted_tail_le μ hμ w N

/-- Setwise reconstruction of a countable signed fibre interchanges with
a measurable test whose absolute moment is summable over the rows. -/
theorem packet9RouteB_weightedOccurrenceFibre_hasSum_integral_of_setwise
    {I X : Type*} [Countable I] [MeasurableSpace X]
    (row : I → VectorMeasure X ℂ) (v : VectorMeasure X ℂ)
    (h : (∑' i, (row i).variation univ) ≠ ⊤)
    (hSet : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E))
    (F : X → ℂ) (hF : Measurable F)
    (hMoment : (∑' i, ∫⁻ x, ‖F x‖ₑ ∂(row i).variation) ≠ ⊤) :
    HasSum (fun i => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; row i])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; v]) := by
  classical
  obtain ⟨e,he⟩ := exists_injective_nat I
  let rows : ℕ → VectorMeasure X ℂ := Function.extend e row 0
  have hExtend {Y : Type} [Zero Y] (φ : VectorMeasure X ℂ → Y) (hφ : φ 0 = 0) :
      (fun n => φ (rows n)) = Function.extend e (fun i => φ (row i)) 0 := by
    funext n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i,rfl⟩ := hn
      simp only [rows, he.extend_apply]
    · simp [rows, Function.extend_apply', hn, hφ]
  have hm := hExtend (Y := ℝ≥0∞) (fun u => u.variation univ) (by simp)
  have hfin : (∑' n, (rows n).variation univ) ≠ ⊤ := by
    rw [hm, ((hasSum_extend_zero he).2 ENNReal.summable.hasSum).tsum_eq]
    exact h
  have hfinMoment : (∑' n, ∫⁻ x, ‖F x‖ₑ ∂(rows n).variation) ≠ ⊤ := by
    rw [hExtend (fun u => ∫⁻ x, ‖F x‖ₑ ∂u.variation) (by simp),
      ((hasSum_extend_zero he).2 ENNReal.summable.hasSum).tsum_eq]
    exact hMoment
  have hv : referenceUV_sumCoefficients rows hfin = v := by
    ext E hE
    change (∑' n, rows n E) = v E
    rw [hExtend (fun u => u E) (by simp)]
    exact ((hasSum_extend_zero he).2 (hSet E hE)).tsum_eq
  let test (u : VectorMeasure X ℂ) := ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; u]
  have hsum : HasSum (fun n => test (rows n)) (test v) := by
    simpa only [hv] using packet9RouteB_weightedOccurrenceSeries_hasSum_integral rows hfin F hF hfinMoment
  rw [hExtend test (by simp [test])] at hsum
  exact (hasSum_extend_zero he).1 hsum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
