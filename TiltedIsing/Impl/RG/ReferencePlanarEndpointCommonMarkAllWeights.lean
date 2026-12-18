-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarEndpointCommonMarksAllWeights
public import TiltedIsing.Impl.RG.ReferencePlanarPeriodizedFixedReserve
import Mathlib.Tactic

/-! # Initial-mark bound for the common planar endpoint family

The retained coefficients are chosen before the coupling. The sampler and
scale reserves remain explicit in this intermediate bound toward.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The common retained endpoint family satisfies the initial-mark estimate
on the fixed half-disc, whenever the displayed sampling reserves hold. -/
theorem referencePlanar_commonMarks_initialBound_allWeights [JetSamplingKernel] :
    ∃ cS c C c₀ κ γ ρ : ℝ, ∃ B : ℝ≥0∞,
      1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧ 0 < κ ∧ 0 < γ ∧ 0 < ρ ∧ B ≠ ⊤ ∧
      ∃ μ : ∀ f : ℕ, (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ (f : ℕ) (hf : 2 ≤ f ∧ Even f) (α : Fin f → Bool × Bool) (r N : ℕ),
        let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (μ f α r - referencePlanar_coefficient (r := r + 1)
            (Fin.elim0 : Fin 0 → Bool) α 0 N j).variation) ≤
          (2 * B * ((ENNReal.ofReal (1 / 4096 : ℝ))^f *
            ((ENNReal.ofReal γ)⁻¹)^(r+1))) *
            (3 / 4 : ℝ≥0∞)^N * (1 - 3 / 4 : ℝ≥0∞)⁻¹) ∧
      ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ ≤ 1 / 2 →
      ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients μ f α r).variation Set.univ) ≠ ⊤,
      ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
      ∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ κ → κ' ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
      ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
        2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ' →
      let s := infraredScale D 0
      let A := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
      ENNReal.ofReal (2 * ρr * Real.sqrt s) * A ≤ ENNReal.ofReal (2 * ρ) →
      ∀ p : Fin 2 → ℝ × ℝ,
      let ν := fun f α => referenceUV_sumCoefficients
        (fun r => g^(r+1) • referencePlanar_retainedCoefficients μ f α r) (ht f α)
      let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
      let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
      V.IsIrrelevant ∧ V.normAt κr ρr s ≤
        ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
          (ENNReal.ofReal (s^(-2 : ℝ)) *
            ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
              (4 * (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹))))) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, Hmark⟩ :=
    referencePlanar_initialMark_of_planarTheoremOne
  obtain ⟨κ, γ, ρ, B, hκ, hγ, hρ, hB, μ, hμ, H⟩ :=
    referencePlanar_fixedReserve_commonMarks_allWeights
  refine ⟨cS, c, C, c₀, κ, γ, ρ, B, hcS, hc, hC, hc₀, hκ, hγ, hρ, hB, μ, hμ, ?_⟩
  intro g hg
  obtain ⟨ν, hs, ht, heq, hOne⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro D hD hd κ' hκ' hκ'κ hκc κr ρr hκr hκrc hρr hκs s A ha p ν' k V
  have hOne' := hOne κ' hκ'κ _ ha
  have hbound := Hmark D hD hd κ' hκ' hκc κr ρr hκr hκrc hρr hκs p _ _ hOne'
  rw [← heq] at hbound
  exact hbound

end TiltedIsing.Impl.RG
