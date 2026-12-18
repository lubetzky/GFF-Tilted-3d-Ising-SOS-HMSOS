-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointReducedWeight
import Mathlib.Tactic

/-! # Planar UV endpoint: initial mark estimate -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Quantitative helper toward (§5.7.3 [`sec:height-gaussianity`]). The planar
Gaussian endpoint gives irrelevant initial marks, with a geometric bound
uniform in the Fermi points. The convergence clause identifies the ultraviolet
limits. Its explicit parameter reserves remain to be discharged in the final
source-facing statement. -/
theorem referencePlanar_initialMarks_irrelevant_uniform :
    ∃ cS cT C c₀ : ℝ, 1 ≤ cS ∧ 0 < cT ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (ε : ℝ), 0 < ε → Real.sqrt 1000 * ε ≤ 1 / 64 →
    ∃ κ ρ γ : ℝ, ∃ Bt : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ Bt ≠ ⊤ ∧
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ κ₁ : ℝ, 0 ≤ κ₁ → κ₁ ≤ κ → κ₁ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ cT → 0 ≤ ρr →
        2 * κr * Real.sqrt s ≤ 2 * κ₁ →
        4 * (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) * ENNReal.ofReal ε < 1 →
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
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
          (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).IsIrrelevant ∧
          (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).normAt κr ρr s ≤
            ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
              (ENNReal.ofReal (s^(-2 : ℝ)) *
                ((Bt + 2 * Bt * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
                  (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
                  (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
                  (1 - 4 * (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) * ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, Hmark⟩ :=
    referencePlanar_endpointMark_normAt_le_of_variation
  refine ⟨cS, cT, C, c₀, hcS, hcT, hC, hc₀, ?_⟩
  intro ε hε hsmall
  obtain ⟨κ, ρ, γ, Bt, hκ, hρ, hγ, hBt, H⟩ :=
    referencePlanar_endpoint_evaluate_reducedWeight ε hε hsmall
  refine ⟨κ, ρ, γ, Bt, hκ, hρ, hγ, hBt, ?_⟩
  intro D hD hd κ₁ hκ₁ hκ₁κ hκ₁c s B κr ρr hκr hκrc hρr hκs ha g hg
  obtain ⟨μ, hΔ, hs, hz, hp, hb⟩ := H g (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) hg ha
  refine ⟨μ, hΔ, hs, ?_⟩
  intro p ν k
  obtain ⟨hi, hn⟩ := Hmark D hD hd κ₁ hκ₁ hκ₁c κr ρr hκr hκrc hρr hκs p ν
    (fun n α => (hp n α).1) (fun n α => (hp n α).2)
  exact ⟨hi, hn.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl (hb κ₁ hκ₁κ))))⟩

end TiltedIsing.Impl.RG
