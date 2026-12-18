-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedBudgetAll
public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedInputsAllEndpoint

/-! # Adapted endpoint with quantitative budget

The joint bounds supply both the endpoint and its transported norm bound.
The remaining quantitative inequality is stated explicitly for later selection
of a coupling disc at the common flow constants. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The quantitative estimate discharges the endpoint's abstract budget input. -/
theorem referencePlanar_adaptedInputs_of_quantitative_budget [JetSamplingKernel] :
    ∃ cS c C₀ c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ (κ : ℝ), (hκ : 0 ≤ κ) → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants),
      C.κ ≤ c → 2 * C.κ * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (s Δ ε ρ : ℝ) (A : AdaptedInfraredCutoffData) (ch : Bool → ℂ) (g : ℂ)
      (budget : ℝ), 0 < s → 0 < Δ → (∀ ω, ch ω ≠ 0) →
      0 < ε → 0 < ρ → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∀ (γ B : ℝ≥0∞), γ ≠ 0 → γ ≠ ⊤ → B ≠ ⊤ →
      (∀ N, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ
        (referenceUV_sourceFugacity ρ 0)
        (referencePlanar_widthSteinerInputMass (s / Real.sqrt Δ) 0 N κ
          (referenceUV_fermionFugacity ε 0)) ≤ B) →
      (∀ N, referencePlanar_widthNormalizedCutoffDifference (s / Real.sqrt Δ)
        0 (N+1) N κ ε ρ γ ≤ 2*B*(3/4 : ℝ≥0∞)^N) →
    let J : ℂ := ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
    let t := g * J^2 * (ch false * ch true)
    ‖t‖ₑ * γ⁻¹ < 1 →
    let a := ENNReal.ofReal (2 * C.ρ * Real.sqrt (infraredScale D 0)) *
      ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt (infraredScale D 0) / 2)^4) * C₀) *
      max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)
    4*a*ENNReal.ofReal ε < 1 →
    ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/C.κ^4) *
      (ENNReal.ofReal ((infraredScale D 0)^(-2 : ℝ)) * ‖J*g*(ch false*ch true)‖ₑ *
        ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * γ⁻¹ *
          (1-‖t‖ₑ*γ⁻¹)⁻¹ * (1-4*a*ENNReal.ofReal ε)⁻¹))) ≤ ENNReal.ofReal budget →
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      AdaptedIdentificationInputs D p C s Δ A ch g (fun f α =>
        (J * g * (ch false * ch true) *
          (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • W f α) W budget := by
  obtain ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, H⟩ :=
    referencePlanar_adaptedMark_budget_of_jointBounds_all
  refine ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, ?_⟩
  intro D hD hd κ hκ hκc p C hCc hκs s Δ ε ρ A ch g budget hs hΔ hch
    hε hρ hsmall γ B hγ hγt hBt hB hdiff J t ht a ha hbudget
  apply referencePlanar_adaptedInputs_of_jointBounds_endpoint_all D p C s Δ κ ε ρ
    A ch g budget hs hΔ hch hκ hε hρ hsmall γ B hγ hγt hBt hB hdiff ht
  intro W hW
  apply (H D hD hd κ hκ hκc C.κ C.ρ C.κ_pos hCc
    (by linarith [C.rho_ge_one]) hκs (s / Real.sqrt Δ) ε ρ
    (div_pos hs (Real.sqrt_pos.2 hΔ)) hε hρ hsmall γ B hγ hγt hBt hB hdiff
    p J g t ch ?_ ht W hW ha).trans hbudget
  intro hg
  exact referencePlanar_adaptedFrameCoupling_ne_zero s A ch g hs hch hg

end TiltedIsing.Impl.RG
