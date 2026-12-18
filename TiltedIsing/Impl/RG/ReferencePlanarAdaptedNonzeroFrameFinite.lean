-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroFrameFinite

/-! # Finite variation of nonzero-coupling frame endpoints -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A setwise frame endpoint is finite when its shifted endpoint series is
finite and the coupling is nonzero. -/
theorem referencePlanar_nonzeroFrame_finite_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg0 : g ≠ 0) (hg : ‖g‖ₑ * γ⁻¹ < 1)
    (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool)
    (hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (W : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hl : ∀ S, MeasurableSet S → Tendsto
      (fun N => referenceUV_sumCoefficients
        (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
          width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu N) S)
      atTop (nhds (W S))) : IsFiniteMeasure W.variation := by
  obtain ⟨μ, _, hlim, he, _⟩ :=
    referencePlanar_widthEndpoint_evaluate_sourceFree_of_jointBounds width κ ε ρ hκ hε hρ
      γ B hγ hγt hBt hB hΔ g 0 hg (by simp)
  have hs : ∀ N, (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
      width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
    intro N
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact referencePlanar_widthSeries_shifted_of_jointBound width κ ε ρ hκ hε
      γ B hγ hγt hBt N (hB N) f hf α g hg
  have hlim' : ∀ n N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α n -
      referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
        (Sum.inl ⟨0, by omega⟩)).variation) ≤
      (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(3/4 : ℝ≥0∞)^N*
        (1-3/4 : ℝ≥0∞)⁻¹ := by
    intro n N
    rw [← referencePlanar_firstSlot_eq f hf.1]
    exact hlim f hf α n N
  have hframe := referencePlanar_widthFrameLimit_of_jointBound width κ ε ρ hκ hε γ B
    hγ hγt hBt hB f hf α g hg0 hg (μ f α) hu hs (he f α) hlim'
  have heq : W = g⁻¹ • referenceUV_sumCoefficients
      (fun n => g^(n+1) • μ f α n) (he f α) := by
    ext S hS
    exact tendsto_nhds_unique (hl S hS) (hframe S hS)
  rw [heq, VectorMeasure.variation_smul]
  haveI : IsFiniteMeasure (referenceUV_sumCoefficients
      (fun n => g^(n+1) • μ f α n) (he f α)).variation :=
    referencePlanar_endpointSeries_finite _ (he f α)
  infer_instance

/-- The converted frame endpoint is finite and pinned throughout the coupling disc. -/
theorem referencePlanar_widthFrame_converted_support_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg : ‖g‖ₑ * γ⁻¹ < 1)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hu : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) N,
      (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤)
    (hl : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)) (hu f hf α N) S)
        atTop (nhds (W f α S))) :
    ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure W n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure W n α).variation, x 0 = 0) := by
  apply referencePlanar_widthFrame_converted_support width g W hu
  · intro f hf α
    by_cases hz : g = 0
    · subst g
      exact referencePlanar_zeroFrame_finite_of_jointBounds width κ ε ρ hκ hε hρ
        γ B hγ hγt hBt hB hΔ f hf α (hu f hf α) (W f α) (hl f hf α)
    · exact referencePlanar_nonzeroFrame_finite_of_jointBounds width κ ε ρ hw hκ hε hρ
        hsmall γ B hγ hγt hBt hB hΔ g hz hg f hf α (hu f hf α) (W f α) (hl f hf α)
  · exact hl

end TiltedIsing.Impl.RG
