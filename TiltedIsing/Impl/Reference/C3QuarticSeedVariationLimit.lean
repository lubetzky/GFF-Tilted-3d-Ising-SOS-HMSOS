-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # Volume exhaustion of the evaluated ordinary UV seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The variation of the difference of two evaluated coefficient series
is bounded by the sum of the order-by-order variation distances. -/
theorem packet7C3SeedSeries_etvDist_le
    {X : Type*} [MeasurableSpace X] (U V : ℕ → VectorMeasure X ℂ)
    (hU : (∑' n, (U n).variation univ) ≠ ⊤)
    (hV : (∑' n, (V n).variation univ) ≠ ⊤) :
    VectorMeasure.etvDist (referenceUV_sumCoefficients U hU) (referenceUV_sumCoefficients V hV) ≤
      ∑' n, VectorMeasure.etvDist (U n) (V n) := by
  have hDist : (∑' n, VectorMeasure.etvDist (U n) (V n)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ∑' n, ((U n).variation univ + (V n).variation univ))
      ?_ (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_add]
      exact ENNReal.add_ne_top.mpr ⟨hU, hV⟩
    · simpa only [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] using
        VectorMeasure.etvDist_triangle (U n) 0 (V n)
  have hDiff : referenceUV_sumCoefficients U hU - referenceUV_sumCoefficients V hV =
      referenceUV_sumCoefficients (fun n => U n - V n) hDist := by
    ext E hE
    have hSum (W : ℕ → VectorMeasure X ℂ) (hW : (∑' n, (W n).variation univ) ≠ ⊤) :
        Summable (fun n => W n E) := by
      apply Summable.of_enorm
      exact ne_top_of_le_ne_top hW (ENNReal.tsum_le_tsum fun n =>
        (VectorMeasure.enorm_measure_le_variation _ _).trans (measure_mono (subset_univ E)))
    change (∑' n, U n E) - (∑' n, V n E) = ∑' n, (U n E - V n E)
    exact ((hSum U hU).tsum_sub (hSum V hV)).symm
  rw [VectorMeasure.etvDist, hDiff]
  refine (referenceUV_sumCoefficients_variation_le _ hDist univ).trans_eq ?_
  exact Measure.sum_apply _ MeasurableSet.univ

/-- A period-independent summable bound on the order-by-order variation
distances passes the volume limit through the evaluated UV leaf.
It applies to the coupling-weighted coefficients, before Fourier
sampling or the quadratic and quartic local subtractions. -/
theorem packet7C3SeedSeries_etvDist_tendsto_of_dominated
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι)
    (U : ι → ℕ → VectorMeasure X ℂ) (V : ℕ → VectorMeasure X ℂ)
    (hU : ∀ i, (∑' n, (U i n).variation univ) ≠ ⊤)
    (hV : (∑' n, (V n).variation univ) ≠ ⊤)
    (a : ℕ → ℝ≥0∞) (ha : (∑' n, a n) ≠ ⊤)
    (hdom : ∀ᶠ i in l, ∀ n, VectorMeasure.etvDist (U i n) (V n) ≤ a n)
    (hLim : ∀ n, Tendsto (fun i => VectorMeasure.etvDist (U i n) (V n)) l (𝓝 0)) :
    Tendsto (fun i => VectorMeasure.etvDist
      (referenceUV_sumCoefficients (U i) (hU i)) (referenceUV_sumCoefficients V hV)) l (𝓝 0) := by
  let d i n := VectorMeasure.etvDist (U i n) (V n)
  have han (n : ℕ) : a n ≠ ⊤ := ne_top_of_le_ne_top ha (ENNReal.le_tsum n)
  have hReal : Tendsto (fun i => ∑' n, (d i n).toReal) l (𝓝 0) := by
    simpa only [tsum_zero] using (tendsto_tsum_of_dominated_convergence (ENNReal.summable_toReal ha)
      (f := fun i n => (d i n).toReal) (g := fun _ => (0 : ℝ))
      (fun n => by
        have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp (hLim n)
        change Tendsto (fun i => (d i n).toReal) l (𝓝 ((0 : ℝ≥0∞).toReal)) at h
        simpa only [ENNReal.toReal_zero] using h)
      (hdom.mono fun i hi n => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.toReal_mono (han n) (hi n)))
  have hSum : Tendsto (fun i => ∑' n, d i n) l (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hReal
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [hdom] with i hi
    change ENNReal.ofReal (∑' n, (d i n).toReal) = ∑' n, d i n
    rw [← ENNReal.tsum_toReal_eq (fun n => ne_top_of_le_ne_top (han n) (hi n))]
    exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ha (ENNReal.tsum_le_tsum hi))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    (fun _ => zero_le) (fun i => packet7C3SeedSeries_etvDist_le (U i) V (hU i) hV)

/-- The fixed-radius order bound controls every order at a smaller
coupling by a geometric series. This extracts the order majorant from
a volume-uniform bound on the weighted UV mass. -/
theorem packet7C3SeedSeries_orderMajorant_of_weightedMass
    {X ι : Type*} [MeasurableSpace X]
    (U : ι → ℕ → VectorMeasure X ℂ) (V : ℕ → VectorMeasure X ℂ)
    (u : ℂ) {γ A B : ℝ≥0∞} (hγ : γ ≠ ⊤) (hu : ‖u‖ₑ < γ)
    (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hU : ∀ i, (∑' r : ℕ, γ^(r+1) * (U i (r+1)).variation univ) ≤ A)
    (hV : (∑' r : ℕ, γ^(r+1) * (V (r+1)).variation univ) ≤ B) :
    let a (r : ℕ) := (A+B) * (‖u‖ₑ/γ)^(r+1)
    (∑' r, a r) ≠ ⊤ ∧ ∀ i r, ‖u^(r+1)‖ₑ *
      VectorMeasure.etvDist (U i (r+1)) (V (r+1)) ≤ a r := by
  intro a
  have hγ₀ : γ ≠ 0 := (zero_le.trans_lt hu).ne'
  let q := ‖u‖ₑ/γ
  have hq : q < 1 := by
    change ‖u‖ₑ/γ < 1
    rwa [ENNReal.div_lt_iff (Or.inl hγ₀) (Or.inl hγ), one_mul]
  have hGeom : (∑' r : ℕ, q^(r+1)) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top (ne_top_of_lt hq)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hq)))
  refine ⟨?_, ?_⟩
  · change (∑' r : ℕ, (A+B) * q^(r+1)) ≠ ⊤
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hA,hB⟩) hGeom
  · intro i r
    have hUp := (ENNReal.le_tsum (f := fun k : ℕ =>
      γ^(k+1) * (U i (k+1)).variation univ) r).trans (hU i)
    have hVp := (ENNReal.le_tsum (f := fun k : ℕ =>
      γ^(k+1) * (V (k+1)).variation univ) r).trans hV
    have hDist := VectorMeasure.etvDist_triangle (U i (r+1)) 0 (V (r+1))
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] at hDist
    have hScale : ‖u^(r+1)‖ₑ = q^(r+1) * γ^(r+1) := by
      rw [enorm_pow, ← mul_pow, ENNReal.div_mul_cancel hγ₀ hγ]
    rw [hScale, mul_assoc]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl hDist)).trans ?_
    rw [mul_add (γ^(r+1))]
    exact (mul_le_mul' (le_refl (q^(r+1))) (add_le_add hUp hVp)).trans_eq (mul_comm _ _)

end TiltedIsing.Impl.Reference
