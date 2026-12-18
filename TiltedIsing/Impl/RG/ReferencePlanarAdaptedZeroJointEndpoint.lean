-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroFrameLimit
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedEndpointAssembly

/-! # Zero-coupling endpoint from joint bounds

The order-one weighted endpoint estimate supplies the zero-coupling frame
limit under the same joint bounds used for nonzero coupling. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The joint cutoff estimates give a setwise zero-coupling frame endpoint. -/
theorem referencePlanar_widthZeroFrame_endpoint_of_jointBounds
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, ((0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
          atTop (nhds (W f α S)) := by
  classical
  have H (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) :
      ∃ μ : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ S, MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (μ S)) := by
    obtain ⟨μ, _, hlim⟩ := referencePlanar_widthEndpointCoefficient_limit_of_jointBounds
      width hf κ ε ρ hκ hε hρ γ B hγ hγt hBt hB hΔ 1 Fin.elim0 α
    have ha : γ^1 * (ENNReal.ofReal ρ)^0 * (ENNReal.ofReal ε⁻¹)^f ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hρ))))
        (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
    refine ⟨μ, referencePlanar_widthZeroFrameLimit_of_weighted_geometric width κ hκ f hf α μ
      (hu f hf α) (2*B*(γ^1*(ENNReal.ofReal ρ)^0*(ENNReal.ofReal ε⁻¹)^f)⁻¹ *
        (1-3/4 : ℝ≥0∞)⁻¹) (3/4) (by
          have hi : (γ^1 * (ENNReal.ofReal ρ)^0 * (ENNReal.ofReal ε⁻¹)^f)⁻¹ ≠ ⊤ := by simpa using ha
          have hq : (3/4 : ℝ≥0∞) < 1 := by
            apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
            norm_num [ENNReal.toReal_div]
          have hd : (1 - 3/4 : ℝ≥0∞) ≠ 0 := ne_of_gt (tsub_pos_iff_lt.mpr hq)
          have hd' : (1 - 3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simpa using hd
          exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt) hi) hd') (by
          apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
          norm_num [ENNReal.toReal_div]) ?_⟩
    intro N
    have h := hlim N
    rw [referencePlanar_firstSlot_eq f hf.1] at h
    exact h.trans_eq (by ac_rfl)
  refine ⟨fun f α => if hf : 2 ≤ f ∧ Even f then Classical.choose (H f hf α) else 0, ?_⟩
  intro f hf α S hS
  simpa [hf] using (Classical.choose_spec (H f hf α) S hS)

/-- The zero-coupling frame endpoint needs no separate summability input. -/
theorem referencePlanar_widthZeroFrame_endpoint_of_jointBounds_summable
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
            (by
              rw [← referencePlanar_firstSlot_eq f hf.1]
              exact referencePlanar_widthSeries_zero_summable width ε hw hε hsmall f hf α N) S)
          atTop (nhds (W f α S)) := by
  exact referencePlanar_widthZeroFrame_endpoint_of_jointBounds width κ ε ρ hκ hε hρ
    γ B hγ hγt hBt hB hΔ (by
      intro f hf α N
      rw [← referencePlanar_firstSlot_eq f hf.1]
      exact referencePlanar_widthSeries_zero_summable width ε hw hε hsmall f hf α N)

/-- The frame endpoint exists throughout the coupling disc, including zero. -/
theorem referencePlanar_widthFrame_endpoint_all_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1) :
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Filter.Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
            (by
              rw [← referencePlanar_firstSlot_eq f hf.1]
              exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε
                hsmall γ B hγ hγt hBt N (hB N) f hf α g hg) S)
          Filter.atTop (nhds (W f α S)) := by
  by_cases hz : g = 0
  · subst g
    exact referencePlanar_widthZeroFrame_endpoint_of_jointBounds_summable width κ ε ρ
      hw hκ hε hρ hsmall γ B hγ hγt hBt hB hΔ
  · exact referencePlanar_widthFrame_endpoint_of_jointBounds width κ ε ρ hw hκ hε hρ
      hsmall γ B hγ hγt hBt hB hΔ g hz hg

end TiltedIsing.Impl.RG
