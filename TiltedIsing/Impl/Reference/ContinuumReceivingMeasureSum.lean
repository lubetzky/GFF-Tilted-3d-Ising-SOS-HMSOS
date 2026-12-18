-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import Mathlib.MeasureTheory.VectorMeasure.Integral
import TiltedIsing.Impl.Reference.ContinuumIncomingLimit
import Mathlib.Tactic

/-! # Signed sums of receiving coefficient measures -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem receivingMeasureSum_sub_prefix {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' n, (μ n).variation univ) ≠ ⊤) (N : ℕ) :
    ∃ htail : (∑' n, (μ (n + N)).variation univ) ≠ ⊤,
      referenceUV_sumCoefficients μ hμ - ∑ n ∈ Finset.range N, μ n =
        referenceUV_sumCoefficients (fun n => μ (n + N)) htail := by
  have htail : (∑' n, (μ (n + N)).variation univ) ≠ ⊤ := by
    apply ne_top_of_le_ne_top hμ
    exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : ℕ => n + N)
      (fun _ _ h => Nat.add_right_cancel h) (fun n => (μ n).variation univ)
  refine ⟨htail, ?_⟩
  ext E hE : 1
  have hnorm : (∑' n, ‖μ n E‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top hμ (ENNReal.tsum_le_tsum fun n =>
      (VectorMeasure.enorm_measure_le_variation (μ n) E).trans (measure_mono (subset_univ _)))
  have hs : Summable (fun n => μ n E) := Summable.of_enorm hnorm
  simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply]
  change (∑' n, μ n E) - (∑ n ∈ Finset.range N, μ n E) = ∑' n, μ (n + N) E
  exact sub_eq_iff_eq_add.mpr ((hs.sum_add_tsum_nat_add N).symm.trans (add_comm _ _))

/-- The full signed sum and any finite prefix differ by at most the
weighted variations of the omitted histories. This applies also to
weights vanishing at the local contact, provided the input series has
finite unweighted variation (the proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem receivingMeasureSum_weighted_tail_le {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' n, (μ n).variation univ) ≠ ⊤)
    (w : X → ℝ≥0∞) (N : ℕ) :
    (∫⁻ x, w x ∂(referenceUV_sumCoefficients μ hμ - ∑ n ∈ Finset.range N, μ n).variation)
      ≤ ∑' n, ∫⁻ x, w x ∂(μ (n + N)).variation := by
  obtain ⟨htail, heq⟩ := receivingMeasureSum_sub_prefix μ hμ N
  rw [heq]
  exact (lintegral_mono' (referenceUV_sumCoefficients_variation_le _ htail) le_rfl).trans_eq
    (lintegral_sum_measure _ _)

/-- A bounded measurable test of the signed coefficient sum equals the
absolutely convergent sum of the corresponding signed tests. The test
may be a finite-period phase or the constant zero-momentum probe
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem hasSum_receivingMeasureSum_integral {X : Type*} [MeasurableSpace X]
    (μ : ℕ → VectorMeasure X ℂ) (hμ : (∑' n, (μ n).variation univ) ≠ ⊤)
    (F : X → ℂ) (hF : Measurable F) {C : ℝ} (hbound : ∀ x, ‖F x‖ ≤ C) :
    HasSum (fun n => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ n])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_sumCoefficients μ hμ]) := by
  let ν := referenceUV_sumCoefficients μ hμ
  let P (N : ℕ) := ∑ n ∈ Finset.range N, μ n
  let B := ContinuousLinearMap.mul ℝ ℂ
  let m (n : ℕ) := (μ n).variation univ
  have hm (n : ℕ) : m n ≠ ⊤ := ne_top_of_le_ne_top hμ (ENNReal.le_tsum n)
  have (n : ℕ) : IsFiniteMeasure (μ n).variation := ⟨lt_top_iff_ne_top.mpr (hm n)⟩
  have : IsFiniteMeasure ν.variation := by
    refine ⟨(Measure.le_iff.mp (referenceUV_sumCoefficients_variation_le μ hμ) _
      MeasurableSet.univ).trans_lt ?_⟩
    simpa only [Measure.sum_apply _ MeasurableSet.univ] using lt_top_iff_ne_top.mpr hμ
  have (N : ℕ) : IsFiniteMeasure (P N).variation :=
    isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _)
  have htail (N : ℕ) : (P N - ν).variation univ ≤ ∑' n, m (n + N) := by
    rw [← VectorMeasure.variation_neg, neg_sub]
    simpa only [lintegral_one] using receivingMeasureSum_weighted_tail_le μ hμ (fun _ => 1) N
  have hvar : Tendsto (fun N => (P N - ν).variation univ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (ENNReal.tendsto_sum_nat_add m hμ)
      (fun _ => zero_le) htail
  have hlim := tendsto_receivingIntegral_of_variation P hvar (fun _ => F) F
    (Eventually.of_forall fun _ => hF) (Eventually.of_forall fun _ => hbound)
    (ae_of_all _ fun _ => tendsto_const_nhds)
  have hnorm (n : ℕ) :
      ‖∫ᵛ x, F x ∂[B; μ n]‖ ≤ (C * ‖B‖) * (m n).toReal :=
    VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ hbound)
  have hs : Summable (fun n => ∫ᵛ x, F x ∂[B; μ n]) :=
    ((ENNReal.summable_toReal hμ).mul_left (C * ‖B‖)).of_norm_bounded hnorm
  apply (hs.hasSum_iff_tendsto_nat).2
  convert hlim using 1
  funext N
  symm
  exact VectorMeasure.integral_finsetSum_vectorMeasure fun n _ =>
    Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ hbound)

end TiltedIsing.Impl.Reference.Packet7R1
