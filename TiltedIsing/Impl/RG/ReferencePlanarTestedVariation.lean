-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Weighted variation from tested shell estimates -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

private theorem phase_norm_le_one (z : ℂ) : ‖z⁻¹ * (‖z‖ : ℂ)‖ ≤ 1 := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Bounded measurable complex tests dominated by a real weight
detect its full weighted variation, even for measures with atoms. -/
theorem referencePlanar_weightedVariation_le_of_complexTests
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    [IsFiniteMeasure μ.variation]
    (w : X → ℝ) (hw : Measurable w) (hw₀ : ∀ x, 0 ≤ w x)
    (B : ℝ) (hwB : ∀ x, w x ≤ B)
    (C : ℝ≥0∞)
    (htest : ∀ F : X → ℂ, Measurable F → (∀ x, ‖F x‖ ≤ w x) →
      ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ C) :
    (∫⁻ x, ENNReal.ofReal (w x) ∂μ.variation) ≤ C := by
  classical
  let mul := ContinuousLinearMap.mul ℝ ℂ
  let W : X → ℂ := fun x => w x
  have hW : Measurable W := Complex.continuous_ofReal.measurable.comp hw
  have hi : μ.Integrable W := Integrable.of_bound hW.aestronglyMeasurable B
    (Eventually.of_forall fun x => by simpa [W, Real.norm_of_nonneg (hw₀ x)] using hwB x)
  let ν := μ.withDensity W mul
  have : IsFiniteMeasure ν.variation := referenceUV_withComplexDensity_finiteVariation μ W hi
  have hmul (x y : ℂ) : ‖mul x y‖₊ = ‖x‖₊ * ‖y‖₊ := by
    simpa only [mul, ContinuousLinearMap.mul_apply'] using nnnorm_mul x y
  have hvar : ν.variation univ = ∫⁻ x, ENNReal.ofReal (w x) ∂μ.variation := by
    rw [show ν = μ.withDensity W mul by rfl, VectorMeasure.variation_withDensity hi hmul,
      VectorMeasure.variation_transpose_eq μ mul hmul, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm, show ‖W x‖ = w x by simp [W, Real.norm_of_nonneg (hw₀ x)]]
  rw [← hvar]
  by_contra! hbad
  obtain ⟨P, _, hpd, hP, hbad⟩ := ν.exists_lt_sum_of_lt_variation MeasurableSet.univ hbad
  let phase (A : Set X) : ℂ := (ν A)⁻¹ * (‖ν A‖ : ℂ)
  let G (x : X) := ∑ A ∈ P, A.indicator (fun _ : X => phase A) x
  have hG : Measurable G := Finset.measurable_sum _ fun A hA =>
    measurable_const.indicator (hP A hA)
  have hG₁ (x : X) : ‖G x‖ ≤ 1 := by
    dsimp only [G]
    by_cases hex : ∃ A ∈ P, x ∈ A
    · obtain ⟨A, hA, hx⟩ := hex
      rw [Finset.sum_eq_single_of_mem A hA, Set.indicator_of_mem hx]
      · exact phase_norm_le_one (ν A)
      · intro D hD hDA
        exact Set.indicator_of_notMem
          (fun hd => Set.disjoint_left.mp (hpd hD hA hDA) hd hx) _
    · rw [Finset.sum_eq_zero]
      · simp
      · intro A hA
        exact Set.indicator_of_notMem (fun hx => hex ⟨A, hA, hx⟩) _
  have hp (A : Set X) : phase A * ν A = (‖ν A‖ : ℂ) := by
    by_cases ha : ν A = 0
    · simp [phase, ha]
    · change ((ν A)⁻¹ * (‖ν A‖ : ℂ)) * ν A = _
      rw [mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  have hGi (A : Set X) (hA : A ∈ P) : ν.Integrable (A.indicator fun _ : X => phase A) :=
    Integrable.of_bound (measurable_const.indicator (hP A hA)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]
          exact phase_norm_le_one (ν A)
        · simp [Set.indicator_of_notMem hx])
  have hpair : (∫ᵛ x, G x ∂[mul; ν]) = ∑ A ∈ P, (‖ν A‖ : ℂ) := by
    rw [VectorMeasure.integral_finsetSum P hGi]
    exact Finset.sum_congr rfl fun A hA => by
      rw [VectorMeasure.integral_indicator_const _ (hP A hA), ContinuousLinearMap.mul_apply', hp]
  have hread : (∫ᵛ x, G x ∂[mul; ν]) = ∫ᵛ x, (G x * W x) ∂[mul; μ] := by
    simpa only [ν, mul, Function.id_comp, id_eq, VectorMeasure.map_id] using
      referenceUV_pair_weightedPushforward μ W hi id measurable_id G hG 1 hG₁
  have htestG := htest (fun x => G x * W x) (hG.mul hW) (fun x => by
    rw [norm_mul, show ‖W x‖ = w x by simp [W, Real.norm_of_nonneg (hw₀ x)]]
    exact mul_le_of_le_one_left (hw₀ x) (hG₁ x))
  change ‖∫ᵛ x, (G x * W x) ∂[mul; μ]‖ₑ ≤ C at htestG
  rw [← hread, hpair, ← Complex.ofReal_sum, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg (Finset.sum_nonneg fun A _ => norm_nonneg (ν A)),
    ENNReal.ofReal_sum_of_nonneg (fun A _ => norm_nonneg (ν A))] at htestG
  simp only [ofReal_norm] at htestG
  exact (not_lt_of_ge htestG) hbad

end TiltedIsing.Impl.RG
