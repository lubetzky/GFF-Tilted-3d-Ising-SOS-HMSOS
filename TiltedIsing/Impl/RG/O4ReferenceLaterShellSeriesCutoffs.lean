-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.O4ReferenceLaterShellCoefficientSeries
import Mathlib.Tactic

/-! # Both cutoff limits of a normally summed signed action -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- The normal signed coefficient sum has finite variation. -/
theorem o4SumCoefficients_finiteVariation
    {X : Type*} [MeasurableSpace X] (μ : ℕ → VectorMeasure X ℂ)
    (h : (∑' r, (μ r).variation Set.univ) ≠ ⊤) :
    IsFiniteMeasure (referenceUV_sumCoefficients μ h).variation := by
  constructor
  refine lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top h ?_)
  exact (referenceUV_sumCoefficients_variation_le μ h Set.univ).trans_eq
    (Measure.sum_apply _ MeasurableSet.univ)

private theorem o4Variation_univ_le_of_tendsto
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι) [l.NeBot]
    (μ : ι → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ) (B : ℝ≥0∞)
    (h : Tendsto (fun i => (μ i).etvDist ν) l (𝓝 0))
    (hB : ∀ᶠ i in l, (μ i).variation Set.univ ≤ B) : ν.variation Set.univ ≤ B := by
  have ht : Tendsto (fun i => (μ i).etvDist ν + B) l (𝓝 B) := by
    simpa only [zero_add] using h.add_const B
  apply le_of_tendsto_of_tendsto tendsto_const_nhds ht
  filter_upwards [hB] with i hi
  have he := VectorMeasure.etvDist_triangle ν (μ i) 0
  simp only [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_comm ν (μ i)] at he
  exact he.trans (add_le_add le_rfl hi)

/-- A common variation envelope survives the period and UV limits and
permits both limits to be taken through the signed coefficient sum.
The order of limits is period first at each fixed UV cutoff. -/
theorem o4SumCoefficients_double_limit_of_dominated
    {X : Type*} [MeasurableSpace X]
    (T : ℕ → ℝ → ℕ → VectorMeasure X ℂ)
    (P : ℕ → ℕ → VectorMeasure X ℂ) (Q : ℕ → VectorMeasure X ℂ)
    (B : ℕ → ℝ≥0∞) (hB : (∑' r, B r) ≠ ⊤)
    (hT : ∀ N L, (∑' r, (T N L r).variation Set.univ) ≠ ⊤)
    (hSize : ∀ N, ∀ᶠ L in atTop, ∀ r, (T N L r).variation Set.univ ≤ B r)
    (hPer : ∀ N r, Tendsto (fun L => (T N L r).etvDist (P N r)) atTop (𝓝 0))
    (hUV : ∀ r, Tendsto (fun N => (P N r).etvDist (Q r)) atTop (𝓝 0)) :
    ∃ hP : ∀ N, (∑' r, (P N r).variation Set.univ) ≠ ⊤,
    ∃ hQ : (∑' r, (Q r).variation Set.univ) ≠ ⊤,
      (∀ N, Tendsto (fun L => (referenceUV_sumCoefficients (T N L) (hT N L)).etvDist
        (referenceUV_sumCoefficients (P N) (hP N))) atTop (𝓝 0)) ∧
      Tendsto (fun N => (referenceUV_sumCoefficients (P N) (hP N)).etvDist
        (referenceUV_sumCoefficients Q hQ)) atTop (𝓝 0) := by
  have hP (N r : ℕ) : (P N r).variation Set.univ ≤ B r :=
    o4Variation_univ_le_of_tendsto atTop (fun L => T N L r) (P N r) (B r)
      (hPer N r) ((hSize N).mono fun _ h => h r)
  have hQ (r : ℕ) : (Q r).variation Set.univ ≤ B r :=
    o4Variation_univ_le_of_tendsto atTop (fun N => P N r) (Q r) (B r)
      (hUV r) (Eventually.of_forall fun N => hP N r)
  have hP' (N : ℕ) : (∑' r, (P N r).variation Set.univ) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (ENNReal.tsum_le_tsum (hP N))
  have hQ' : (∑' r, (Q r).variation Set.univ) ≠ ⊤ :=
    ne_top_of_le_ne_top hB (ENNReal.tsum_le_tsum hQ)
  let E (r : ℕ) := B r+B r
  have hE : (∑' r, E r) ≠ ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_ne_top.mpr ⟨hB,hB⟩
  have hdiff (r : ℕ) (μ ν : VectorMeasure X ℂ) (h₁ : μ.variation Set.univ ≤ B r)
      (h₂ : ν.variation Set.univ ≤ B r) : μ.etvDist ν ≤ E r := by
    have h := VectorMeasure.etvDist_triangle μ 0 ν
    rw [VectorMeasure.etvDist_zero_right,VectorMeasure.etvDist_zero_left] at h
    exact h.trans (add_le_add h₁ h₂)
  refine ⟨hP',hQ',fun N => ?_,?_⟩
  · exact o4SumCoefficients_tendsto_of_dominated atTop (T N) (P N) (hT N) (hP' N) E hE
      ((hSize N).mono fun L h r => hdiff r (T N L r) (P N r) (h r) (hP N r)) (hPer N)
  · exact o4SumCoefficients_tendsto_of_dominated atTop P Q hP' hQ' E hE
      (Eventually.of_forall fun N r => hdiff r (P N r) (Q r) (hP N r) (hQ r)) hUV

end TiltedIsing.Impl.RG
