-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthUniformFixedExponent
public import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone

/-! # Reduction of the planar decay exponent

The exponent selected before the fugacity can be decreased to meet the fixed
initial-scale sampling margin without changing the endpoint estimates. -/

public section
open MeasureTheory
open scoped ENNReal BigOperators
namespace TiltedIsing.Impl.RG

/-- The width-family coefficient mass is monotone in the Steiner exponent. -/
theorem referencePlanar_widthSteinerInputMass_mono_exponent
    (w : ℝ) (h : ℤ) (n : ℕ) (κ κ' A : ℝ) (hκ : κ' ≤ κ) (r q f : ℕ) :
    referencePlanar_widthSteinerInputMass w h n κ' A r q f ≤
      referencePlanar_widthSteinerInputMass w h n κ A r q f := by
  classical
  unfold referencePlanar_widthSteinerInputMass
  split <;> rename_i hf
  · apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro χ hχ
    apply Finset.sum_le_sum
    intro β hβ
    haveI : Nonempty (Fin f ⊕ Fin q) := ⟨finSumFinEquiv.symm ⟨0, by omega⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ κ' hκ x
  · exact le_rfl

/-- The corresponding cutoff-difference mass has the same monotonicity. -/
theorem referencePlanar_widthSteinerInputDifferenceMass_mono_exponent
    (w : ℝ) (h : ℤ) (n p : ℕ) (κ κ' A : ℝ) (hκ : κ' ≤ κ) (r q f : ℕ) :
    referencePlanar_widthSteinerInputDifferenceMass w h n p κ' A r q f ≤
      referencePlanar_widthSteinerInputDifferenceMass w h n p κ A r q f := by
  classical
  unfold referencePlanar_widthSteinerInputDifferenceMass
  split <;> rename_i hf
  · apply mul_le_mul' le_rfl
    apply Finset.sum_le_sum
    intro χ hχ
    apply Finset.sum_le_sum
    intro β hβ
    haveI : Nonempty (Fin f ⊕ Fin q) := ⟨finSumFinEquiv.symm ⟨0, by omega⟩⟩
    exact lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ κ' hκ x
  · exact le_rfl

/-- A positive prescribed margin can be imposed before choosing the fugacity. -/
theorem referencePlanar_widthEndpoint_jointBounds_with_margin
    (width margin : ℝ) (hwidth : 0 < width) (hmargin : 0 < margin) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ margin ∧ ∀ (ε : ℝ), 0 < ε →
      Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      (∀ N : ℕ, referenceUV_uvNormScale 0 *
        referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
          (referencePlanar_widthSteinerInputMass width 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B) ∧
      (∀ N : ℕ, referencePlanar_widthNormalizedCutoffDifference width 0 (N + 1) N κ ε ρ
        (ENNReal.ofReal γ) ≤ 2 * B * (3 / 4 : ℝ≥0∞) ^ N) := by
  obtain ⟨k, hk, H⟩ := referencePlanar_widthEndpoint_jointBounds_fixedExponent width hwidth
  let κ := min k margin
  have hkκ : κ ≤ k := min_le_left _ _
  refine ⟨κ, lt_min hk hmargin, min_le_right _ _, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, γ, B, hρ, hγ, hB, habs, hdiff⟩ := H ε hε hsmall
  refine ⟨ρ, γ, B, hρ, hγ, hB, ?_, ?_⟩
  · intro N
    refine (mul_le_mul' le_rfl ?_).trans (habs N)
    unfold referenceUV_uvJointMass
    apply ENNReal.tsum_le_tsum; intro r
    apply ENNReal.tsum_le_tsum; intro q
    apply ENNReal.tsum_le_tsum; intro f
    exact mul_le_mul' le_rfl
      (referencePlanar_widthSteinerInputMass_mono_exponent width 0 N k κ _ hkκ r q f)
  · intro N
    refine (show referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ
      (ENNReal.ofReal γ) ≤ referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N k ε ρ
      (ENNReal.ofReal γ) from ?_).trans (hdiff N)
    unfold referencePlanar_widthNormalizedCutoffDifference referenceUV_uvJointMass
    apply mul_le_mul' le_rfl
    apply ENNReal.tsum_le_tsum; intro r
    apply ENNReal.tsum_le_tsum; intro q
    apply ENNReal.tsum_le_tsum; intro f
    exact mul_le_mul' le_rfl
      (referencePlanar_widthSteinerInputDifferenceMass_mono_exponent width 0 (N+1) N k κ _ hkκ r q f)

/-- The fixed-scale sampling margin is available at the transported width. -/
theorem referencePlanar_widthEndpoint_jointBounds_adapted_margin
    (s Δ c₀ : ℝ) (D : InfraredShellData)
    (hs : 0 < s) (hΔ : 0 < Δ) (hc₀ : 0 < c₀) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      (∀ N : ℕ, referenceUV_uvNormScale 0 *
        referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
          (referencePlanar_widthSteinerInputMass (s / Real.sqrt Δ) 0 N κ
            (referenceUV_fermionFugacity ε 0)) ≤ B) ∧
      (∀ N : ℕ, referencePlanar_widthNormalizedCutoffDifference (s / Real.sqrt Δ)
        0 (N + 1) N κ ε ρ (ENNReal.ofReal γ) ≤ 2 * B * (3 / 4 : ℝ≥0∞) ^ N) := by
  apply referencePlanar_widthEndpoint_jointBounds_with_margin
  · exact div_pos hs (Real.sqrt_pos.2 hΔ)
  · exact div_pos (mul_pos hc₀ (Real.sqrt_pos.2
      (div_pos D.dStar.property (by positivity)))) (by positivity)

end TiltedIsing.Impl.RG
