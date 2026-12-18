-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticEvaluatedSeed
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Tactic

/-! # Signed test pairing of the evaluated ordinary restart -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- Integration against the evaluated vector measure is the signed
sum of its test pairings. Absolute tested mass pays for the interchange.
This applies to both the plateau Fourier tests and the first moments
of the ordinary restart. -/
theorem packet7C3Seed_test_hasSum
    {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' r, (μ r).variation univ) ≠ ⊤)
    (F : X → ℂ) (hF : Measurable F)
    (hMass : (∑' r, ∫⁻ x, ‖F x‖ₑ ∂(μ r).variation) ≠ ⊤) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    HasSum (fun r => ∫ᵛ x, F x ∂[B; μ r])
      (∫ᵛ x, F x ∂[B; referenceUV_sumCoefficients μ hμ]) := by
  classical
  intro B
  let M := referenceUV_sumCoefficients μ hμ
  let a (r : ℕ) := ∫⁻ x, ‖F x‖ₑ ∂(μ r).variation
  have hInt (r : ℕ) : (μ r).Integrable F :=
    ⟨hF.aestronglyMeasurable, (ENNReal.le_tsum (f := a) r).trans_lt hMass.lt_top⟩
  have hM : M.Integrable F := by
    refine ⟨hF.aestronglyMeasurable, ?_⟩
    refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le μ hμ) le_rfl).trans_lt ?_
    rw [lintegral_sum_measure]
    exact hMass.lt_top
  let tail (s : Finset ℕ) (r : ℕ) := if r ∉ s then μ r else 0
  have hTail (s : Finset ℕ) : (∑' r, (tail s r).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hμ (ENNReal.tsum_le_tsum fun r => ?_)
    by_cases hr : r ∈ s <;> simp [tail,hr]
  have hDiff (s : Finset ℕ) : M - ∑ r ∈ s, μ r = referenceUV_sumCoefficients (tail s) (hTail s) := by
    ext E hE
    have hS : Summable (fun r => μ r E) := by
      apply Summable.of_norm
      have hTerm : (∑' r, ‖(μ r) E‖ₑ) ≠ ⊤ := ne_top_of_le_ne_top hμ
        (ENNReal.tsum_le_tsum fun r => (VectorMeasure.enorm_measure_le_variation _ E).trans
          (measure_mono (subset_univ E)))
      simpa only [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.summable_toReal hTerm
    have hSum := hS.sum_add_tsum_compl (s := s)
    have hTailEq : (∑' r : ↥((↑s : Set ℕ)ᶜ), μ r E) = ∑' r, tail s r E := by
      rw [tsum_subtype ((↑s : Set ℕ)ᶜ) (fun r => μ r E)]
      apply tsum_congr
      intro r
      by_cases hr : r ∈ s <;> simp [Set.indicator,tail,hr]
    rw [hTailEq] at hSum
    change (∑' r, μ r E) - (∑ r ∈ s, μ r) E = ∑' r, tail s r E
    have hEval (A : Finset ℕ) : (∑ r ∈ A, μ r) E = ∑ r ∈ A, μ r E := by
      induction A using Finset.induction_on with
      | empty => simp
      | insert r A hr hA =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, add_apply, hA]
    rw [hEval s]
    linear_combination -hSum
  have hBound (s : Finset ℕ) :
      ‖(∑ r ∈ s, ∫ᵛ x, F x ∂[B; μ r]) - (∫ᵛ x, F x ∂[B; M])‖ₑ ≤
        ‖B‖ₑ * ∑' r : ↥((↑s : Set ℕ)ᶜ), a r := by
    rw [enorm_sub_rev, ← VectorMeasure.integral_finsetSum_vectorMeasure (fun r _ => hInt r),
      ← VectorMeasure.integral_sub_vectorMeasure hM
        (VectorMeasure.Integrable.finsetSum_vectorMeasure (fun r _ => hInt r)), hDiff]
    refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans (mul_le_mul' le_rfl ?_)
    refine (lintegral_mono' (referenceUV_sumCoefficients_variation_le _ (hTail s)) le_rfl).trans_eq ?_
    rw [lintegral_sum_measure, tsum_subtype]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ s <;> simp [Set.indicator,a,tail,hr]
  change Tendsto (fun s : Finset ℕ => ∑ r ∈ s, ∫ᵛ x, F x ∂[B; μ r]) atTop
    (𝓝 (∫ᵛ x, F x ∂[B; M]))
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  have hLimit := ENNReal.Tendsto.const_mul (a := ‖B‖ₑ)
    (ENNReal.tendsto_tsum_compl_atTop_zero hMass) (Or.inr enorm_ne_top)
  rw [mul_zero] at hLimit
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLimit (fun _ => bot_le) hBound

end TiltedIsing.Impl.Reference
