-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticSeedVariationLimit
import Mathlib.Tactic

/-! # Evaluated volume limits from uniform bounds on the ordinary restart orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- A volume-uniform bound on each weighted cutoff order also bounds the
corresponding plane order. At a smaller coupling the evaluated sums on
both sides are finite and converge in total variation. -/
theorem packet7C3SeedSeries_evaluatedVolume_of_orderBound
    {X ι : Type*} [MeasurableSpace X] (l : Filter ι) [NeBot l]
    (U : ι → ℕ → VectorMeasure X ℂ) (V : ℕ → VectorMeasure X ℂ)
    (u : ℂ) {γ A : ℝ≥0∞} (hγ : γ ≠ ⊤) (hu : ‖u‖ₑ < γ) (hA : A ≠ ⊤)
    (hBound : ∀ i r, γ^(r+1) * (U i r).variation univ ≤ A)
    (hLim : ∀ r, Tendsto (fun i => VectorMeasure.etvDist (U i r) (V r)) l (𝓝 0)) :
    ∃ (hU : ∀ i, (∑' r, (u^(r+1) • U i r).variation univ) ≠ ⊤)
      (hV : (∑' r, (u^(r+1) • V r).variation univ) ≠ ⊤),
      Tendsto (fun i => VectorMeasure.etvDist
        (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • U i r) (hU i))
        (referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V r) hV)) l (𝓝 0) := by
  have hγ₀ : γ ≠ 0 := (zero_le.trans_lt hu).ne'
  let q := ‖u‖ₑ / γ
  have hq : q < 1 := by
    change ‖u‖ₑ / γ < 1
    rwa [ENNReal.div_lt_iff (Or.inl hγ₀) (Or.inl hγ), one_mul]
  have hGeom (B : ℝ≥0∞) (hB : B ≠ ⊤) : (∑' r : ℕ, B * q^(r+1)) ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one]
    exact ENNReal.mul_ne_top hB (ENNReal.mul_ne_top (ne_top_of_lt hq)
      (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hq))))
  have hPlane (r : ℕ) : γ^(r+1) * (V r).variation univ ≤ A := by
    have h := ENNReal.Tendsto.const_mul (a := γ^(r+1)) (hLim r)
      (Or.inr (ENNReal.pow_ne_top hγ))
    rw [mul_zero] at h
    have h' := tendsto_const_nhds.add h (a := A)
    rw [add_zero] at h'
    apply ge_of_tendsto h'
    filter_upwards with i
    have he := VectorMeasure.etvDist_triangle (V r) (U i r) 0
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_right,
      VectorMeasure.etvDist_comm (V r) (U i r)] at he
    rw [add_comm] at he
    exact ((mul_le_mul' le_rfl he).trans_eq (mul_add _ _ _)).trans
      (add_le_add_left (hBound i r) _)
  have hScale (r : ℕ) : ‖u^(r+1)‖ₑ = q^(r+1) * γ^(r+1) := by
    rw [enorm_pow, ← mul_pow, ENNReal.div_mul_cancel hγ₀ hγ]
  have hScaledMass (M : ℕ → VectorMeasure X ℂ)
      (hM : ∀ r, γ^(r+1) * (M r).variation univ ≤ A) :
      (∑' r, (u^(r+1) • M r).variation univ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hGeom A hA) (ENNReal.tsum_le_tsum fun r => ?_)
    simp only [VectorMeasure.variation_smul, Measure.smul_apply, ENNReal.smul_def,
      smul_eq_mul, ← enorm_eq_nnnorm, hScale, mul_assoc]
    exact (mul_le_mul' le_rfl (hM r)).trans_eq (mul_comm _ _)
  refine ⟨fun i => hScaledMass (U i) (hBound i), hScaledMass V hPlane, ?_⟩
  have hDist (i : ι) (r : ℕ) :
      VectorMeasure.etvDist (u^(r+1) • U i r) (u^(r+1) • V r) =
        ‖u^(r+1)‖ₑ * VectorMeasure.etvDist (U i r) (V r) := by
    rw [VectorMeasure.etvDist, ← smul_sub, VectorMeasure.variation_smul]
    rfl
  refine packet7C3SeedSeries_etvDist_tendsto_of_dominated l
    (fun i r => u^(r+1) • U i r) (fun r => u^(r+1) • V r) _ _
    (fun r => (A+A) * q^(r+1)) (hGeom _ (ENNReal.add_ne_top.mpr ⟨hA,hA⟩)) ?_ ?_
  · filter_upwards with i r
    have hTriangle := VectorMeasure.etvDist_triangle (U i r) 0 (V r)
    rw [VectorMeasure.etvDist_zero_right, VectorMeasure.etvDist_zero_left] at hTriangle
    rw [hDist, hScale, mul_assoc]
    exact ((mul_le_mul' le_rfl ((mul_le_mul' le_rfl hTriangle).trans_eq (mul_add _ _ _))).trans
      (mul_le_mul' le_rfl (add_le_add (hBound i r) (hPlane r)))).trans_eq (mul_comm _ _)
  · intro r
    simp only [hDist]
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖u^(r+1)‖ₑ) (hLim r)
      (Or.inr enorm_ne_top)

end TiltedIsing.Impl.Reference
