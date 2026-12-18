-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroJointEndpoint
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedSetwiseSupport

/-! # Finite variation of the zero-coupling frame endpoint -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The retained zero-coupling frame endpoint has finite variation. -/
theorem referencePlanar_zeroFrame_finite_of_jointBounds
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (hu : ∀ N, (∑' n, ((0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hl : ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S)
      atTop (nhds (W S))) :
    IsFiniteMeasure W.variation := by
  obtain ⟨μ, hμ, hlim⟩ := referencePlanar_widthEndpointCoefficient_limit_of_jointBounds
    width hf κ ε ρ hκ hε hρ γ B hγ hγt hBt hB hΔ 1 Fin.elim0 α
  have ha : γ^1 * (ENNReal.ofReal ρ)^0 * (ENNReal.ofReal ε⁻¹)^f ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ) (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hρ))))
      (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))))
  have hfinite : μ.variation univ ≠ ⊤ := by
    letI : Nonempty (Fin f ⊕ Fin 0) := ⟨Sum.inl ⟨0, by omega⟩⟩
    apply ne_top_of_le_ne_top _ ((show μ.variation univ ≤ ∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation from by
      rw [← lintegral_one]
      exact lintegral_mono (referencePlanar_steinerWeight_one_le κ hκ)).trans hμ)
    have hi : (γ^1 * (ENNReal.ofReal ρ)^0 * (ENNReal.ofReal ε⁻¹)^f)⁻¹ ≠ ⊤ := by simpa using ha
    have hq : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hBt,
      ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt)
        (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hq)))⟩) hi
  have hlim' := referencePlanar_widthZeroFrameLimit_of_weighted_geometric width κ hκ f hf α μ hu
    (2*B*(γ^1*(ENNReal.ofReal ρ)^0*(ENNReal.ofReal ε⁻¹)^f)⁻¹ *
      (1-3/4 : ℝ≥0∞)⁻¹) (3/4) (by
        have hq : (3/4 : ℝ≥0∞) < 1 := by
          apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
          norm_num [ENNReal.toReal_div]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt)
          (ENNReal.inv_ne_top.mpr ha)) (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_iff_lt.mpr hq)))) (by
        apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_div]) (by
          intro N
          have h := hlim N
          rw [referencePlanar_firstSlot_eq f hf.1] at h
          exact h.trans_eq (by ac_rfl))
  have heq : W = μ := by
    ext S hS
    exact tendsto_nhds_unique (hl S hS) (hlim' S hS)
  rw [heq]
  exact ⟨lt_top_iff_ne_top.mpr hfinite⟩

/-- The zero-coupling converted endpoint has both finite variation and the
pinned-root support required by the adapted sampler. -/
theorem referencePlanar_zeroFrame_converted_support_of_jointBounds
    (width κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, ((0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hl : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => (0 : ℂ)^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (W f α S))) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure W n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure W n α).variation, x 0 = 0) := by
  apply referencePlanar_widthFrame_converted_support width 0 W hu
  · intro f hf α
    exact referencePlanar_zeroFrame_finite_of_jointBounds width κ ε ρ hκ hε hρ
      γ B hγ hγt hBt hB hΔ f hf α (hu f hf α) (W f α) (hl f hf α)
  · exact hl

end TiltedIsing.Impl.RG
