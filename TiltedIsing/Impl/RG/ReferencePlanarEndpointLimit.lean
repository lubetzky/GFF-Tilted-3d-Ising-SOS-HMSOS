-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCoefficients

import Mathlib.Tactic

/-! # Weighted continuum coefficient limits at the UV endpoint -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The planar Steiner weight dominates one. -/
theorem referencePlanar_steinerWeight_one_le {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    1 ≤ referencePlanar_steinerWeight κ x := by
  classical
  let W := Finset.univ.image x
  have hW : W.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  change (1 : ℝ≥0∞) ≤ ENNReal.ofReal (referenceUV_steinerWeight κ W)
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerWeight
  have hpoly : (1 : ℝ) ≤ (1 + Metric.diam (W : Set (ℝ × ℝ))) ^ 2 := by
    nlinarith [Metric.diam_nonneg (s := (W : Set (ℝ × ℝ))),
      sq_nonneg (Metric.diam (W : Set (ℝ × ℝ)))]
  have he : (1 : ℝ) ≤ Real.exp (2 * κ * referenceUV_steinerLength W) :=
    Real.one_le_exp (mul_nonneg (by positivity) (referenceUV_steinerLength_nonneg W hW))
  exact one_le_mul_of_one_le_of_one_le hpoly he

/-- The actual positive-fermion coefficients have cutoff limits
as weighted vector measures, in the same collision-compatible
chart and with both coupling and degree decay. -/
theorem referencePlanar_endpointCoefficient_limit_of_jointBounds
    {f q : ℕ} (hf : 2 ≤ f ∧ Even f)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_steinerInputMass 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N : ℕ,
      referencePlanar_normalizedCutoffDifference 0 (N+1) N κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N)
    (r : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool) :
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    let W (N : ℕ) := referencePlanar_coefficient (r := r) χ α 0 N j
    let U := (γ^r*(ENNReal.ofReal ρ)^q*(ENNReal.ofReal ε⁻¹)^f)⁻¹
    ∃ μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ,
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation) ≤ (B+2*B*(1-3/4 : ℝ≥0∞)⁻¹)*U ∧
      ∀ N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ-W N).variation) ≤
        (2*B*U)*(3/4 : ℝ≥0∞)^N*(1-3/4 : ℝ≥0∞)⁻¹ := by
  intro j W U
  let w := referencePlanar_steinerWeight (I := Fin f ⊕ Fin q) κ
  let : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let a := γ^r*(ENNReal.ofReal ρ)^q*(ENNReal.ofReal ε⁻¹)^f
  have ha : a ≠ 0 := by
    unfold a
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ)
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hρ)))) (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
  have hat : a ≠ ⊤ := by unfold a; finiteness
  have hU : U ≠ ⊤ := by change a⁻¹ ≠ ⊤; simpa using ha
  have hsource : referenceUV_sourceFugacity ρ 0 = ENNReal.ofReal ρ := by
    simp [referenceUV_sourceFugacity]
  have hfield : ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f) = (ENNReal.ofReal ε⁻¹)^f := by
    unfold referenceUV_fermionFugacity
    rw [zpow_zero, Real.sqrt_one, one_div, ENNReal.ofReal_pow (show 0 ≤ ε⁻¹ by positivity)]
  have hA (N : ℕ) : a*(∫⁻ x, w x ∂(W N).variation) ≤ B := by
    have H := referencePlanar_endpointCoefficient_weightedVariation_le_of_jointBound hf N r κ ε ρ γ B (hAbs N) χ α
    dsimp only at H
    rw [hsource, hfield] at H
    exact H
  have hStep (N : ℕ) : (∫⁻ x, w x ∂(W (N+1)-W N).variation) ≤ (2*B*U)*(3/4 : ℝ≥0∞)^N := by
    have H := referencePlanar_endpointCoefficient_weightedDifference_le_of_cutoffBound hf (N+1) N r κ ε ρ γ
      (2*B*(3/4 : ℝ≥0∞)^N) (hΔ N) χ α
    dsimp only at H
    rw [hsource, hfield] at H
    have h := mul_le_mul' (le_rfl (a := U)) H
    rw [← mul_assoc, show U*a = 1 from ENNReal.inv_mul_cancel ha hat, one_mul] at h
    exact h.trans_eq (by ac_rfl)
  obtain ⟨μ,hμ⟩ := referenceUV_weightedCoefficient_limit_of_cutoff_increments W w
    (referencePlanar_steinerWeight_one_le κ hκ) (2*B*U) (3/4 : ℝ≥0∞)
    (by finiteness) (by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]) hStep
  refine ⟨μ, ?_, hμ⟩
  have hW : (∫⁻ x, w x ∂(W 0).variation) ≤ B*U := by
    have h := mul_le_mul' (le_rfl (a := U)) (hA 0)
    rw [← mul_assoc, show U*a = 1 from ENNReal.inv_mul_cancel ha hat, one_mul] at h
    exact h.trans_eq (mul_comm _ _)
  have hsum : (∫⁻ x, w x ∂μ.variation) ≤
      (∫⁻ x, w x ∂(μ-W 0).variation)+(∫⁻ x, w x ∂(W 0).variation) := by
    have h := lintegral_mono' (μ := ((μ-W 0)+W 0).variation)
      (ν := (μ-W 0).variation+(W 0).variation) VectorMeasure.variation_add_le (le_rfl (a := w))
    rw [sub_add_cancel, lintegral_add_measure] at h
    exact h
  refine hsum.trans ((add_le_add (hμ 0) hW).trans_eq ?_)
  rw [pow_zero, mul_one]
  ring


end TiltedIsing.Impl.RG
