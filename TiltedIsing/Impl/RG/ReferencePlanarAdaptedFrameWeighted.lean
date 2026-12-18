-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedZeroJointEndpoint
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedJointSupport

/-! # Weighted bound for the nonzero frame endpoint

The uniqueness of setwise limits transfers the all-order width-family
estimate to any unshifted frame endpoint, including collision sets. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A frame endpoint at nonzero coupling inherits the width-family degree sum. -/
theorem referencePlanar_widthFrame_weighted_of_jointBounds
    (width κ ε ρ : ℝ) (hw : 0 < width) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
      (referenceUV_sourceFugacity ρ 0)
      (referencePlanar_widthSteinerInputMass width 0 N κ
        (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hΔ : ∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
      2*B*(3/4 : ℝ≥0∞)^N)
    (g : ℂ) (hg0 : g ≠ 0) (hg : ‖g‖ₑ * γ⁻¹ < 1) (a : ℝ≥0∞)
    (ha : 4*a*ENNReal.ofReal ε < 1)
    (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hW : ∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
      MeasurableSet S → Tendsto
        (fun N => referenceUV_sumCoefficients
          (fun n => g^n • referencePlanar_widthCoefficient (r := n+1)
            width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
          (by rw [← referencePlanar_firstSlot_eq f hf.1];
              exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε
                hsmall γ B hγ hγt hBt N (hB N) f hf α g hg) S)
        atTop (nhds (W f α S))) :
    (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
      ∫⁻ x, referencePlanar_steinerWeight κ x ∂(referencePlanar_retainedEndpoint W f α).variation) ≤
      ‖g⁻¹‖ₑ * ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (‖g‖ₑ*γ⁻¹) *
        (1-‖g‖ₑ*γ⁻¹)⁻¹ * (1-4*a*ENNReal.ofReal ε)⁻¹) := by
  classical
  obtain ⟨μ, hzero, hlim, he, hsum⟩ :=
    referencePlanar_widthEndpoint_evaluate_sourceFree_of_jointBounds width κ ε ρ hκ hε hρ
      γ B hγ hγt hBt hB hΔ g a hg ha
  let V := fun f α => referenceUV_sumCoefficients (fun n => g^(n+1) • μ f α n) (he f α)
  have hEq (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) :
      W f α = g⁻¹ • V f α := by
    apply VectorMeasure.ext
    intro S hS
    have hu : ∀ N, (∑' n, (g^n • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
      intro N
      rw [← referencePlanar_firstSlot_eq f hf.1]
      exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε hsmall
        γ B hγ hγt hBt N (hB N) f hf α g hg
    have hs : ∀ N, (∑' n, (g^(n+1) • referencePlanar_widthCoefficient (r := n+1)
        width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩)).variation univ) ≠ ⊤ := by
      intro N
      rw [← referencePlanar_firstSlot_eq f hf.1]
      exact referencePlanar_widthSeries_shifted_of_jointBound width κ ε ρ hκ hε
        γ B hγ hγt hBt N (hB N) f hf α g hg
    have hl : ∀ n N, (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μ f α n -
        referencePlanar_widthCoefficient (r := n+1) width Fin.elim0 α 0 N
          (Sum.inl ⟨0, by omega⟩)).variation) ≤
        (2*B*((ENNReal.ofReal ε)^f*(γ⁻¹)^(n+1)))*(3/4 : ℝ≥0∞)^N*
          (1-3/4 : ℝ≥0∞)⁻¹ := by
      intro n N
      rw [← referencePlanar_firstSlot_eq f hf.1]
      exact hlim f hf α n N
    exact tendsto_nhds_unique (hW f hf α S hS)
      (referencePlanar_widthFrameLimit_of_jointBound width κ ε ρ hκ hε γ B hγ hγt hBt hB
        f hf α g hg0 hg (μ f α) hu hs (he f α) hl S hS)
  calc
    _ ≤ ‖g⁻¹‖ₑ * ∑' f, a^f * ∑ α : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f α).variation := by
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro f
      by_cases hf : 2 ≤ f ∧ Even f
      · have hsums : (∑ α : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight κ x ∂(referencePlanar_retainedEndpoint W f α).variation) =
            ‖g⁻¹‖ₑ * ∑ α : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f α).variation := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro α _
          rw [referencePlanar_retainedEndpoint, if_pos hf, hEq f hf α,
            VectorMeasure.variation_smul, lintegral_smul_measure]
          rfl
        rw [hsums]
        exact le_of_eq (mul_left_comm _ _ _)
      · simp [referencePlanar_retainedEndpoint, hf]
    _ ≤ _ := mul_le_mul' le_rfl hsum

end TiltedIsing.Impl.RG
