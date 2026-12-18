-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedInputsBudget
public import TiltedIsing.Impl.RG.ReferencePlanarWidthExponentMargin
public import TiltedIsing.Impl.RG.ReferencePlanarDegreeReserveChoice

/-! # Adapted endpoint with fixed-scale margin

The initial scale is fixed before selecting the decay exponent and the
width-family estimates. The remaining hypotheses concern compatibility with
flow constants and the quantitative coupling budget. -/

public section
open MeasureTheory Set Filter
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The fixed-scale margin is built into the exponent selection. -/
theorem referencePlanar_adaptedInputs_of_width_margin [JetSamplingKernel] :
    ∃ cS c C₀ c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C₀ ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 →
      2 * infraredScale D 0 ≤ 1 →
    ∀ (s Δ : ℝ), 0 < s → 0 < Δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ (ε : ℝ), 0 < ε →
      Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
    ∀ (p : Fin 2 → ℝ × ℝ) (C : JetFlowConstants),
      C.κ ≤ c → 2 * C.κ * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (A : AdaptedInfraredCutoffData) (ch : Bool → ℂ) (g : ℂ)
      (budget : ℝ), (∀ ω, ch ω ≠ 0) →
    let J : ℂ := ((s^2 / |LinearMap.det A.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
    let t := g * J^2 * (ch false * ch true)
    ‖t‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
    let a := ENNReal.ofReal (2 * C.ρ * Real.sqrt (infraredScale D 0)) *
      ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt (infraredScale D 0) / 2)^4) * C₀) *
      max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)
    4*a*ENNReal.ofReal ε < 1 →
    ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/C.κ^4) *
      (ENNReal.ofReal ((infraredScale D 0)^(-2 : ℝ)) * ‖J*g*(ch false*ch true)‖ₑ *
        ((B+2*B*(1-3/4 : ℝ≥0∞)⁻¹) * (ENNReal.ofReal γ)⁻¹ *
          (1-‖t‖ₑ*(ENNReal.ofReal γ)⁻¹)⁻¹ * (1-4*a*ENNReal.ofReal ε)⁻¹))) ≤ ENNReal.ofReal budget →
    ∃ W : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      AdaptedIdentificationInputs D p C s Δ A ch g (fun f α =>
        (J * g * (ch false * ch true) *
          (∏ i, if (α i).2 then ch (α i).1 else 1)⁻¹) • W f α) W budget := by
  obtain ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, H⟩ :=
    referencePlanar_adaptedInputs_of_quantitative_budget
  refine ⟨cS, c, C₀, c₀, hcS, hc, hC₀, hc₀, ?_⟩
  intro D hD hd s Δ hs hΔ
  obtain ⟨κ, hκ, hκc, hbounds⟩ :=
    referencePlanar_widthEndpoint_jointBounds_adapted_margin s Δ c₀ D hs hΔ hc₀
  refine ⟨κ, hκ, ?_⟩
  intro ε hε hsmall
  obtain ⟨ρ, γ, B, hρ, hγ, hB, habs, hdiff⟩ := hbounds ε hε hsmall
  refine ⟨ρ, γ, B, hρ, hγ, hB, ?_⟩
  intro p C hCc hκs A ch g budget hch J t ht a ha hb
  exact H D hD hd κ hκ.le hκc p C hCc hκs s Δ ε ρ A ch g budget
    hs hΔ hch hε hρ hsmall (ENNReal.ofReal γ) B
    (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)) ENNReal.ofReal_ne_top hB habs hdiff ht ha hb

/-- The degree reserve can be selected after the flow and chiral data. -/
theorem referencePlanar_adapted_degreeReserve
    (D : InfraredShellData) (C : JetFlowConstants) (c₀ C₀ : ℝ) (ch : Bool → ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ Real.sqrt 1000 * ε ≤ 1 / 64 ∧
      4 * (ENNReal.ofReal (2 * C.ρ * Real.sqrt (infraredScale D 0)) *
        ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt (infraredScale D 0) / 2)^4) * C₀) *
        max 1 (max ‖(ch false)⁻¹‖ₑ ‖(ch true)⁻¹‖ₑ)) * ENNReal.ofReal ε < 1 := by
  apply referencePlanar_degreeReserve_exists
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  · exact max_ne_top ENNReal.one_ne_top (max_ne_top enorm_ne_top enorm_ne_top)

end TiltedIsing.Impl.RG
