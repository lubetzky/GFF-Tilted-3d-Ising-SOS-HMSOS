-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthDifferenceComparison

/-! # Width-dependent Steiner input mass transfer -/

public section
open MeasureTheory Filter Topology Set
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-! ### The planar input masses -/

/-- The planar copy of `referenceUV_torusSteinerInputMass`: the Steiner-weighted variations
of the planar coefficients at positive even fermion degree, anchored at the first fermion
slot, with the fermion fugacity `A`. -/
@[expose] noncomputable def referencePlanar_widthSteinerInputMass (w : ℝ) (h : ℤ) (n : ℕ) (δ A : ℝ)
    (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A ^ f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight δ x
          ∂(referencePlanar_widthCoefficient (r := r) w χ β h n j).variation
  else 0

/-- The planar copy of `referenceUV_torusSteinerInputDifferenceMass`. -/
@[expose] noncomputable def referencePlanar_widthSteinerInputDifferenceMass (w : ℝ) (h : ℤ) (n n' : ℕ)
    (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ := by
  classical
  exact if hf : 2 ≤ f ∧ Even f then
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    ENNReal.ofReal (A ^ f) *
      ∑ χ : Fin q → Bool, ∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight δ x
          ∂(referencePlanar_widthCoefficient (r := r) w χ β h n j -
            referencePlanar_widthCoefficient (r := r) w χ β h n' j).variation
  else 0

/-- The planar copy of `referenceUV_torusNormalizedCutoffDifference`. -/
@[expose] noncomputable def referencePlanar_widthNormalizedCutoffDifference (w : ℝ) (h : ℤ) (n p : ℕ)
    (κ ε ρ : ℝ) (γ : ℝ≥0∞) : ℝ≥0∞ :=
  referenceUV_uvNormScale h * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
    (referencePlanar_widthSteinerInputDifferenceMass w h n p κ (referenceUV_fermionFugacity ε h))

/-- The torus input mass at side `L_k = k + 1` with the periodized Gaussian. -/
@[expose] noncomputable def referencePlanar_widthTorusInputMass (w : ℝ) (hw : 0 < w) (k M : ℕ) (h : ℤ) (n : ℕ)
    (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  haveI : Fact (0 < w * (referencePlanar_side k / w)) := ⟨mul_pos hw (div_pos (referencePlanar_side_pos k) hw)⟩
  referenceUV_torusSteinerInputMass (w * (referencePlanar_side k / w))
    (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
    (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
      (div_pos (referencePlanar_side_pos k) hw) hw) M h n δ A r q f

/-- The torus input difference mass at side `L_k = k + 1` with the periodized Gaussian. -/
@[expose] noncomputable def referencePlanar_widthTorusInputDifferenceMass (w : ℝ) (hw : 0 < w) (k M : ℕ) (h : ℤ)
    (n n' : ℕ) (δ A : ℝ) (r q f : ℕ) : ℝ≥0∞ :=
  haveI : Fact (0 < w * (referencePlanar_side k / w)) := ⟨mul_pos hw (div_pos (referencePlanar_side_pos k) hw)⟩
  referenceUV_torusSteinerInputDifferenceMass (w * (referencePlanar_side k / w))
    (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
    (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
      (div_pos (referencePlanar_side_pos k) hw) hw)
    M h n n' δ A r q f

theorem referencePlanar_widthSteinerInputMass_le_liminf (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h)
    (hM : h + (n : ℤ) ≤ M) (δ A : ℝ) (hδ : 0 ≤ δ) (r q f : ℕ) :
    referencePlanar_widthSteinerInputMass w h n δ A r q f ≤
      liminf (fun k => referencePlanar_widthTorusInputMass w hw k M h n δ A r q f) atTop := by
  unfold referencePlanar_widthSteinerInputMass referencePlanar_widthTorusInputMass
    referenceUV_torusSteinerInputMass
  by_cases hf : 2 ≤ f ∧ Even f
  · simp only [hf, and_self, ↓reduceDIte]
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun χ _ => le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun β _ => ?_
    rcases Nat.eq_zero_or_pos (r + q) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = 0 := by omega
      rw [referencePlanar_widthCoefficient_zeroOrder, VectorMeasure.variation_zero,
        lintegral_zero_measure]
      exact zero_le
    · have : Nonempty (Fin (r+q)) := ⟨⟨0, hpos⟩⟩
      simpa [referencePlanar_torusSteinerWeight, mul_div_cancel₀ _ (ne_of_gt hw)] using
        (referencePlanar_widthCoefficient_steinerWeight_le_liminf (r := r) w hw M h n hh hM χ β (finSumFinEquiv.symm ⟨0, by omega⟩) δ hδ)
  · simp only [hf, ↓reduceDIte]
    exact zero_le

theorem referencePlanar_widthSteinerInputDifferenceMass_le_liminf (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n n' : ℕ)
    (hh : 0 ≤ h) (hM : h + (n : ℤ) ≤ M) (hM' : h + (n' : ℤ) ≤ M) (δ A : ℝ) (hδ : 0 ≤ δ)
    (r q f : ℕ) :
    referencePlanar_widthSteinerInputDifferenceMass w h n n' δ A r q f ≤
      liminf (fun k => referencePlanar_widthTorusInputDifferenceMass w hw k M h n n' δ A r q f) atTop := by
  unfold referencePlanar_widthSteinerInputDifferenceMass referencePlanar_widthTorusInputDifferenceMass
    referenceUV_torusSteinerInputDifferenceMass
  by_cases hf : 2 ≤ f ∧ Even f
  · simp only [hf, and_self, ↓reduceDIte]
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    refine le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun χ _ => le_trans ?_ (referencePlanar_fintypeSum_liminf_le _)
    refine Finset.sum_le_sum fun β _ => ?_
    rcases Nat.eq_zero_or_pos (r + q) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ q = 0 := by omega
      rw [referencePlanar_widthCoefficient_zeroOrder, referencePlanar_widthCoefficient_zeroOrder, sub_zero,
        VectorMeasure.variation_zero, lintegral_zero_measure]
      exact zero_le
    · have : Nonempty (Fin (r+q)) := ⟨⟨0, hpos⟩⟩
      simpa [referencePlanar_torusSteinerWeight, mul_div_cancel₀ _ (ne_of_gt hw)] using
        (referencePlanar_widthCoefficient_sub_steinerWeight_le_liminf (r := r) w hw M h n n' hh hM hM' χ β (finSumFinEquiv.symm ⟨0, by omega⟩) δ hδ)
  · simp only [hf, ↓reduceDIte]
    exact zero_le

end TiltedIsing.Impl.RG
