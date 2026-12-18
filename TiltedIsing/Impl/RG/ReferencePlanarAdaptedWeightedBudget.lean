-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameWeighted

/-! # Sampled adapted budget from the weighted frame endpoint -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The weighted frame bound and converted support jointly control the physical mark. -/
theorem referencePlanar_adaptedMark_budget_of_jointBounds_nonzero [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ (κ : ℝ), (hκ : 0 ≤ κ) → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (width ε ρ : ℝ), (hw : 0 < width) → (hε : 0 < ε) → 0 < ρ →
      (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) →
    ∀ (γ B : ℝ≥0∞), (hγ : γ ≠ 0) → (hγt : γ ≠ ⊤) → (hBt : B ≠ ⊤) →
      (hB : ∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
        (referenceUV_sourceFugacity ρ 0)
        (referencePlanar_widthSteinerInputMass width 0 N κ
          (referenceUV_fermionFugacity ε 0)) ≤ B) →
      (∀ N, referencePlanar_widthNormalizedCutoffDifference width 0 (N+1) N κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N) →
    ∀ (p : Fin 2 → ℝ × ℝ) (J g t : ℂ) (ch : Bool → ℂ),
      t ≠ 0 → (ht : ‖t‖ₑ * γ⁻¹ < 1) →
    ∀ (W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) S,
        MeasurableSet S → Tendsto
          (fun N => referenceUV_sumCoefficients
            (fun n => t^n • referencePlanar_widthCoefficient (r := n+1)
              width Fin.elim0 α 0 N (Sum.inl ⟨0, by omega⟩))
            (by rw [← referencePlanar_firstSlot_eq f hf.1];
                exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε hsmall γ B hγ hγt
                  hBt N (hB N) f hf α t ht) S)
          atTop (nhds (W f α S))) →
    let s := infraredScale D 0
    let a := ENNReal.ofReal (2 * ρr * Real.sqrt s) *
      ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C) *
      max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)
    4*a*ENNReal.ofReal ε < 1 →
    (referencePlanar_physicalAdaptedMark D p (fun f α =>
      (J*g*(ch false*ch true)*
        (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • W f α)).normAt κr ρr s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) * ‖J*g*(ch false*ch true)‖ₑ *
          (‖t⁻¹‖ₑ * ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (‖t‖ₑ*γ⁻¹) *
            (1-‖t‖ₑ*γ⁻¹)⁻¹ * (1-4*a*ENNReal.ofReal ε)⁻¹)))) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_adaptedMark_budget_of_converted_frame
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs width ε ρ hw hε hρ hsmall
    γ B hγ hγt hBt hB hΔ p J g t ch ht0 ht W hW s a ha
  have hs := referencePlanar_widthFrame_converted_support_of_jointBounds width κ ε ρ
    hw hκ hε hρ hsmall γ B hγ hγt hBt hB hΔ t ht W
    (fun f hf α N => by
      rw [← referencePlanar_firstSlot_eq f hf.1]
      exact referencePlanar_widthSeries_of_jointBound width κ ε ρ hw hκ hε hsmall
        γ B hγ hγt hBt N (hB N) f hf α t ht) hW
  have hb := referencePlanar_widthFrame_weighted_of_jointBounds width κ ε ρ hw hκ hε hρ
    hsmall γ B hγ hγt hBt hB hΔ t ht0 ht a ha W hW
  have hs' : ∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure
      (referencePlanar_retainedEndpoint W) n α).variation ∧
      (∀ᵐ x ∂(referenceTorus_uvLimitMarkMeasure (referencePlanar_retainedEndpoint W) n α).variation,
        x 0 = 0) := by
    intro n α
    have heq : referenceTorus_uvLimitMarkMeasure (referencePlanar_retainedEndpoint W) n α =
        referenceTorus_uvLimitMarkMeasure W n α := by
      unfold referenceTorus_uvLimitMarkMeasure
      split_ifs with h
      · simp [referencePlanar_retainedEndpoint, h]
      · rfl
    rw [heq]
    exact hs n α
  have h := H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p J g ch
    (referencePlanar_retainedEndpoint W) _ hs' hb
  rw [referencePlanar_physicalAdaptedMark_retainedEndpoint] at h
  exact h

end TiltedIsing.Impl.RG
