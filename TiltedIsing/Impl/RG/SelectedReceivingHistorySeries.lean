-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.Tactic

/-! # Signed receiving words from countably many shell histories -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- An absolutely bounded family of signed histories defines a receiving
word on every measurable set, including collision diagonals. -/
theorem exists_receivingWord_of_historyMass {I X : Type*} [Countable I] [MeasurableSpace X]
    (row : I → VectorMeasure X ℂ) (h : (∑' i, (row i).variation univ) ≠ ⊤) :
    ∃ v : VectorMeasure X ℂ, ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E) := by
  classical
  obtain ⟨e, he⟩ := exists_injective_nat I
  let rows : ℕ → VectorMeasure X ℂ := Function.extend e row 0
  have hMass : (fun n => (rows n).variation univ) =
      Function.extend e (fun i => (row i).variation univ) 0 := by
    funext n
    by_cases hn : ∃ i, e i = n
    · obtain ⟨i,rfl⟩ := hn
      simp only [rows, he.extend_apply]
    · simp [rows, Function.extend_apply', hn]
  have hfin : (∑' n, (rows n).variation univ) ≠ ⊤ := by
    rw [hMass, (hasSum_extend_zero he |>.2 ENNReal.summable.hasSum).tsum_eq]
    exact h
  refine ⟨referenceUV_sumCoefficients rows hfin, fun E _ => ?_⟩
  have hb : (∑' n, ‖rows n E‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun n =>
      (VectorMeasure.enorm_measure_le_variation _ _).trans (measure_mono (subset_univ E)))
  have hs : Summable fun n => rows n E :=
    Summable.of_norm (by simpa using ENNReal.summable_toReal hb)
  change HasSum (fun i => row i E) (∑' n, rows n E)
  rw [← hasSum_extend_zero he]
  convert hs.hasSum using 1
  funext n
  by_cases hn : ∃ i, e i = n
  · obtain ⟨i,rfl⟩ := hn
    simp only [rows, he.extend_apply]
  · simp [rows, Function.extend_apply', hn]

/-- The setwise signed sum is bounded by the sum of the individual variation
measures. This bound applies also after subtracting two signed sums. -/
theorem receivingWord_variation_le_of_setwise {I X : Type*} [MeasurableSpace X]
    (row : I → VectorMeasure X ℂ) (v : VectorMeasure X ℂ)
    (h : (∑' i, (row i).variation univ) ≠ ⊤)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E)) :
    v.variation ≤ Measure.sum (fun i => (row i).variation) := by
  apply VectorMeasure.variation_le_of_forall_enorm_le
  intro E hE
  rw [Measure.sum_apply _ hE, ← (hs E hE).tsum_eq]
  have hb : (∑' i, ‖row i E‖ₑ) ≠ ⊤ :=
    ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun i =>
      (VectorMeasure.enorm_measure_le_variation _ _).trans (measure_mono (subset_univ E)))
  have hn : Summable fun i => ‖row i E‖ := by simpa using ENNReal.summable_toReal hb
  rw [← ofReal_norm]
  calc
    _ ≤ ENNReal.ofReal (∑' i, ‖row i E‖) := ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm hn)
    _ = ∑' i, ‖row i E‖ₑ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hn]
      simp only [ofReal_norm]
    _ ≤ _ := ENNReal.tsum_le_tsum fun i => VectorMeasure.enorm_measure_le_variation _ _

/-- Construct the signed sum with the same spatial weight used to bound its histories. -/
theorem exists_receivingWord_of_weightedHistoryMass
    {I X : Type*} [Countable I] [MeasurableSpace X]
    (row : I → VectorMeasure X ℂ) (w : X → ℝ≥0∞) (hw : ∀ x, 1 ≤ w x)
    (B : ℝ≥0∞) (hB : B ≠ ⊤) (h : (∑' i, ∫⁻ x, w x ∂(row i).variation) ≤ B) :
    ∃ v : VectorMeasure X ℂ, (∫⁻ x, w x ∂v.variation) ≤ B ∧
      ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E) := by
  have hfin : (∑' i, (row i).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB ((ENNReal.tsum_le_tsum fun i => ?_).trans h)
    rw [← lintegral_one]
    exact lintegral_mono hw
  obtain ⟨v, hv⟩ := exists_receivingWord_of_historyMass row hfin
  refine ⟨v, ?_, hv⟩
  exact ((lintegral_mono' (receivingWord_variation_le_of_setwise row v hfin hv) le_rfl).trans_eq
    (lintegral_sum_measure _ _)).trans h

end TiltedIsing.Impl.RG
