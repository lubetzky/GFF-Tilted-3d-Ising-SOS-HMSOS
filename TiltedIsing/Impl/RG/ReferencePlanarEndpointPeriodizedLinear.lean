-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointLinearBound
import Mathlib.Tactic

/-! # Parameter selection for periodized planar initial marks -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Quantitative helper toward (§5.7.3 [`sec:height-gaussianity`]): at each
admissible shell datum, choose positive decay and degree weights before the
coupling. On a half-disc the periodized initial-mark norm is bounded linearly
in the normalized coupling, uniformly in the period lattice and unit twist.
The explicit coefficient still depends on the shell datum and the choices
after `ε`; this is not the final source-facing uniform estimate. -/
theorem referencePlanar_periodized_endpoint_linear :
    ∃ cS cT C c₀ : ℝ, 1 ≤ cS ∧ 0 < cT ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ ε : ℝ, 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ γ κ : ℝ, ∃ Bt : ℝ≥0∞, 0 < γ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∃ κr ρr : ℝ, ∃ (hκr : 0 < κr) (hρr : 0 < ρr),
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
    ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
    (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
      let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (μ f α r - referencePlanar_coefficient (r := r + 1)
          (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
        (2 * Bt * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
          (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
    ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
    ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ V.FiniteAt κr ρr (infraredScale D 0) ∧
      let s := infraredScale D 0
    let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
    let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
      (ENNReal.ofReal (s^(-2 : ℝ)) *
        ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))
    A ≠ ⊤ ∧ ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
        (hV : V.FiniteAt κr ρr (infraredScale D 0)),
        ENNReal.ofReal ‖referencePlanar_periodize V Γ θ hθ κr ρr (infraredScale D 0)
          (le_of_lt hκr) hρr (div_pos D.dStar.property (by positivity)) hV‖ ≤ A * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) := by
  obtain ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, H⟩ :=
    referencePlanar_initialMarks_irrelevant_uniform
  refine ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, ρ, γ, Bt, hκ, hρ, hγ, hBt, H⟩ := H ε hε hsmall
  refine ⟨γ, κ, Bt, hγ, ?_⟩
  intro D hD hd
  let s := infraredScale D 0
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  obtain ⟨κ₁, κr, hκ₁, hκ₁κ, hκ₁c, hκr, hκrc, hκs⟩ :=
    referencePlanar_decay_parameter_choice κ c₀ cT s hκ hc₀ hcT hs
  let B : ℝ≥0∞ := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
  obtain ⟨ρr, hρr, ha⟩ := referencePlanar_degree_parameter_choice_half
    (Real.sqrt s) ε B (Real.sqrt_nonneg _) hε.le ENNReal.ofReal_ne_top
  refine ⟨κr, ρr, hκr, hρr, ?_⟩
  intro g hg
  have hg' : ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 := lt_of_le_of_lt hg (by norm_num)
  have ha' : 4 * (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) * ENNReal.ofReal ε < 1 := lt_of_le_of_lt ha (by norm_num)
  obtain ⟨μ, hΔ, hsum, Hμ⟩ := H D hD hd κ₁ hκ₁.le hκ₁κ hκ₁c
    κr ρr hκr hκrc hρr.le hκs ha' g hg'
  refine ⟨μ, hΔ, hsum, ?_⟩
  intro p ν k V
  obtain ⟨hi, hb⟩ := Hμ p
  let a := 4 * (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) * ENNReal.ofReal ε
  let A := ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) *
      ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
        (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
        (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ * (1 - a)⁻¹)))
  have hA : A ≠ ⊤ := referencePlanar_endpoint_majorant_ne_top cS κr s Bt
    ‖g‖ₑ (ENNReal.ofReal γ) a hBt hg' ha'
  have hfin : V.FiniteAt κr ρr s := hb.trans_lt (lt_top_iff_ne_top.mpr hA)
  have hlin := referencePlanar_endpoint_majorant_linear cS κr s Bt
    (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) a hg ha
  have hCfin : (ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
    (ENNReal.ofReal (s^(-2 : ℝ)) *
      ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) * 4)))) ≠ ⊤ := by
    have hgap : (3/4 : ℝ≥0∞) < 1 := by
      apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    have hi : (1-3/4 : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [ne_of_gt (tsub_pos_iff_lt.mpr hgap)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
        (ENNReal.add_ne_top.mpr ⟨hBt, ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hBt) hi⟩) (by norm_num))))
  refine ⟨hi, hfin, hCfin, ?_⟩
  intro Γ _ θ hθ hV
  exact ((referencePlanar_periodize_norm_le V Γ θ hθ κr ρr s hκr.le hρr hs hV).trans hb).trans hlin

end TiltedIsing.Impl.RG
