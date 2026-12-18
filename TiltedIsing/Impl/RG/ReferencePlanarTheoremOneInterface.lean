-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointReducedWeight
import Mathlib.Tactic

/-! # Planar endpoint variation interface

This interface isolates the weighted-variation input to the initial-mark
estimate. It is a helper toward, not the source-facing statement.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- Weighted source-free planar endpoint bound and the support required by
sampling. The measures are the continuum endpoint family. -/
@[expose] def ReferencePlanarTheoremOne
    (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (κ : ℝ) (a M : ℝ≥0∞) : Prop :=
  (∀ n α, IsFiniteMeasure (referenceTorus_uvLimitMarkMeasure ν n α).variation ∧
    ∀ᵐ z ∂(referenceTorus_uvLimitMarkMeasure ν n α).variation, z 0 = 0) ∧
  (∑' f, a^f * ∑ α : Fin f → Bool × Bool,
    ∫⁻ x, referencePlanar_steinerWeight κ x ∂(ν f α).variation) ≤ M

/-- The existing cutoff limits and coupling series supply the planar
weighted-variation interface at any reduced decay parameter. -/
theorem referencePlanar_theoremOne_of_endpoint (ε : ℝ) (hε : 0 < ε)
    (hsmall : Real.sqrt 1000 * ε ≤ 1 / 64) :
    ∃ κ ρ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < κ ∧ 0 < ρ ∧ 0 < γ ∧ B ≠ ⊤ ∧
      ∀ (g : ℂ) (a : ℝ≥0∞), ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
        4 * a * ENNReal.ofReal ε < 1 →
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
          let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂
            (μ f α r - referencePlanar_coefficient (r := r + 1)
              (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
            (2 * B * ((ENNReal.ofReal ε)^f * ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
              (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
        ∃ hs : ∀ f α, (∑' r, (g^(r+1) • μ f α r).variation Set.univ) ≠ ⊤,
        ∀ κ' : ℝ, κ' ≤ κ →
          ReferencePlanarTheoremOne
            (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • μ f α r) (hs f α))
            κ' a
            ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
              (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
              (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
              (1 - 4 * a * ENNReal.ofReal ε)⁻¹) := by
  obtain ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, H⟩ :=
    referencePlanar_endpoint_evaluate_reducedWeight ε hε hsmall
  refine ⟨κ, ρ, γ, B, hκ, hρ, hγ, hB, ?_⟩
  intro g a hg ha
  obtain ⟨μ, hΔ, hs, hz, hp, hb⟩ := H g a hg ha
  exact ⟨μ, hΔ, hs, fun κ' hκ' => ⟨hp, hb κ' hκ'⟩⟩

/-- The planar variation interface supplies the initial-mark estimate.
The scale and sampler reserves are explicit; removing them is still needed
for the source-facing quantifier order. -/
theorem referencePlanar_initialMark_of_planarTheoremOne [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ →
    ∀ (p : Fin 2 → ℝ × ℝ)
      (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
        VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (M : ℝ≥0∞),
      let s := infraredScale D 0
      let B := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
      ReferencePlanarTheoremOne ν κ (ENNReal.ofReal (2*ρr * Real.sqrt s)*B) M →
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).IsIrrelevant ∧
      (referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)).normAt κr ρr s ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) * M)) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, H⟩ :=
    referencePlanar_endpointMark_normAt_le_of_variation
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p ν M s B hOne k
  obtain ⟨hi, hb⟩ := H D hD hd κ hκ hκc κr ρr hκr hκrc hρr hκs p ν
    (fun n α => (hOne.1 n α).1) (fun n α => (hOne.1 n α).2)
  exact ⟨hi, hb.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl hOne.2)))⟩

end TiltedIsing.Impl.RG
