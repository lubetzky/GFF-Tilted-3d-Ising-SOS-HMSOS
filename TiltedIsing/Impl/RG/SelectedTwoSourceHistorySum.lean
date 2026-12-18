-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicAnchoredFromVariation
import TiltedIsing.Impl.Reference.C3QuarticSeedTestPairing
import TiltedIsing.Impl.Reference.C3QuarticSeedVariationLimit

/-! # Summing signed anchored history measures in real period -/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

/-- A common summable majorant for countably many torus and plane histories
gives signed sum measures, with total variation convergence in real period.
The sum of each bounded measurable test uses those same measures. -/
theorem packet8_signedHistorySums_of_eventualMajorant
    {X O : Type*} [MeasurableSpace X] [Countable O]
    (A : ℝ → O → VectorMeasure X ℂ) (B : O → VectorMeasure X ℂ)
    (m : O → ℝ≥0∞) (hm : (∑' o, m o) ≠ ⊤)
    (hB : ∀ o, (B o).variation univ ≤ m o)
    (hA : ∀ᶠ L in atTop, ∀ o, (A L o).variation univ ≤ m o)
    (hLim : ∀ o, Tendsto (fun L => VectorMeasure.etvDist (A L o) (B o)) atTop (𝓝 0)) :
    ∃ (μ : ℝ → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ),
      (∀ L, IsFiniteMeasure (μ L).variation) ∧ IsFiniteMeasure ν.variation ∧
      Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) ∧
      (∀ S, HasSum (fun o => B o S) (ν S)) ∧
      (∀ᶠ L in atTop, ∀ S, HasSum (fun o => A L o S) (μ L S)) ∧
      (∀ (F : X → ℂ), Measurable F → ∀ C : ℝ, (∀ x, ‖F x‖ ≤ C) →
        HasSum (fun o => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; B o])
          (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν])) ∧
      ∀ᶠ L in atTop, ∀ (F : X → ℂ), Measurable F → ∀ C : ℝ, (∀ x, ‖F x‖ ≤ C) →
        HasSum (fun o => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; A L o])
          (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ L]) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat O
  let extend (V : O → VectorMeasure X ℂ) : ℕ → VectorMeasure X ℂ :=
    Function.extend e V (fun _ => 0)
  let a := Function.extend e m (fun _ => 0)
  have hin (V : O → VectorMeasure X ℂ) (o : O) : extend V (e o) = V o :=
    he.extend_apply _ _ _
  have hout (V : O → VectorMeasure X ℂ) (n : ℕ) (hn : n ∉ range e) : extend V n = 0 :=
    Function.extend_apply' _ _ _ hn
  have hain (o : O) : a (e o) = m o := he.extend_apply _ _ _
  have haout (n : ℕ) (hn : n ∉ range e) : a n = 0 :=
    Function.extend_apply' _ _ _ hn
  have ha : (∑' n, a n) ≠ ⊤ := by
    rw [← he.tsum_eq (f := a) (by
      intro n hn
      by_contra h
      exact hn (haout n h))]
    simpa only [Function.comp_def, hain] using hm
  have hExtend (V : O → VectorMeasure X ℂ) (hV : ∀ o, (V o).variation univ ≤ m o)
      (n : ℕ) : (extend V n).variation univ ≤ a n := by
    by_cases hn : n ∈ range e
    · obtain ⟨o, rfl⟩ := hn
      simpa only [hin, hain] using hV o
    · simp [hout V n hn, haout n hn]
  let U (L : ℝ) : ℕ → VectorMeasure X ℂ :=
    if ∀ o, (A L o).variation univ ≤ m o then extend (A L) else 0
  let V := extend B
  have hUle (L : ℝ) (n : ℕ) : (U L n).variation univ ≤ a n := by
    by_cases h : ∀ o, (A L o).variation univ ≤ m o
    · simpa only [U, ite_eq_left h] using hExtend (A L) h n
    · simp [U, h]
  have hU (L : ℝ) : (∑' n, (U L n).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top ha (ENNReal.tsum_le_tsum (hUle L))
  have hV : (∑' n, (V n).variation univ) ≠ ⊤ :=
    ne_top_of_le_ne_top ha (ENNReal.tsum_le_tsum (hExtend B hB))
  have hdom : ∀ L n, VectorMeasure.etvDist (U L n) (V n) ≤ a n + a n := by
    intro L n
    calc
      _ ≤ VectorMeasure.etvDist (U L n) 0 + VectorMeasure.etvDist 0 (V n) :=
        VectorMeasure.etvDist_triangle _ _ _
      _ = (U L n).variation univ + (V n).variation univ := by
        rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left]
      _ ≤ _ := add_le_add (hUle L n) (hExtend B hB n)
  have hEach (n : ℕ) : Tendsto (fun L => VectorMeasure.etvDist (U L n) (V n)) atTop (𝓝 0) := by
    by_cases hn : n ∈ range e
    · obtain ⟨o, rfl⟩ := hn
      refine (hLim o).congr' ?_
      filter_upwards [hA] with L hL
      simp only [U, V, ite_eq_left hL, hin]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hA] with L hL
      rw [show U L = extend (A L) from ite_eq_left hL, hout (A L) n hn]
      change 0 = VectorMeasure.etvDist 0 (extend B n)
      rw [hout B n hn, VectorMeasure.etvDist_self]
  let μ L := referenceUV_sumCoefficients (U L) (hU L)
  let ν := referenceUV_sumCoefficients V hV
  have hFinite (Q : ℕ → VectorMeasure X ℂ) (hQ : (∑' n, (Q n).variation univ) ≠ ⊤) :
      IsFiniteMeasure (referenceUV_sumCoefficients Q hQ).variation := by
    constructor
    refine lt_of_le_of_lt (referenceUV_sumCoefficients_variation_le Q hQ univ) ?_
    rw [Measure.sum_apply _ MeasurableSet.univ]
    exact hQ.lt_top
  have hLimit : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0) := by
    apply packet7C3SeedSeries_etvDist_tendsto_of_dominated atTop U V hU hV (fun n => a n + a n)
    · rw [ENNReal.tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨ha, ha⟩
    · exact Eventually.of_forall hdom
    · exact hEach
  have hSet (Q : O → VectorMeasure X ℂ)
      (hQ : (∑' n, (extend Q n).variation univ) ≠ ⊤) (S : Set X) :
      HasSum (fun o => Q o S) (referenceUV_sumCoefficients (extend Q) hQ S) := by
    have hs : Summable (fun n => extend Q n S) := Summable.of_enorm
      (ne_top_of_le_ne_top hQ (ENNReal.tsum_le_tsum fun n =>
        (VectorMeasure.enorm_measure_le_variation (extend Q n) S).trans (measure_mono (subset_univ S))))
    have h := (he.hasSum_iff (f := fun n => extend Q n S)
      (fun n hn => by simp [hout Q n hn])).mpr hs.hasSum
    change HasSum (fun o => Q o S) (∑' n, extend Q n S)
    simpa only [Function.comp_def, hin] using h
  have hTest (Q : O → VectorMeasure X ℂ)
      (hQ : (∑' n, (extend Q n).variation univ) ≠ ⊤)
      (F : X → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
      HasSum (fun o => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; Q o])
        (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_sumCoefficients (extend Q) hQ]) := by
    have hMass : (∑' n, ∫⁻ x, ‖F x‖ₑ ∂(extend Q n).variation) ≠ ⊤ := by
      refine ne_top_of_le_ne_top
        (b := ENNReal.ofReal C * ∑' n, (extend Q n).variation univ)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hQ) ?_
      · rw [← ENNReal.tsum_mul_left]
        apply ENNReal.tsum_le_tsum
        intro n
        rw [← lintegral_const]
        exact lintegral_mono fun x => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hC x)
    have h := (he.hasSum_iff
      (f := fun n => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; extend Q n])
      (fun n hn => by simp [hout Q n hn])).mpr
        (packet7C3Seed_test_hasSum (extend Q) hQ F hF hMass)
    simpa only [Function.comp_def, hin] using h
  refine ⟨μ, ν, fun L => hFinite _ _, hFinite _ _, hLimit, hSet B hV, ?_, hTest B hV, ?_⟩
  · filter_upwards [hA] with L hL
    have hQ : (∑' n, (extend (A L) n).variation univ) ≠ ⊤ := by
      simpa only [U, ite_eq_left hL] using hU L
    simpa only [μ, U, ite_eq_left hL] using hSet (A L) hQ
  · filter_upwards [hA] with L hL
    have hQ : (∑' n, (extend (A L) n).variation univ) ≠ ⊤ := by
      simpa only [U, ite_eq_left hL] using hU L
    simpa only [μ, U, ite_eq_left hL] using hTest (A L) hQ

end TiltedIsing.Impl.RG.Weak51
