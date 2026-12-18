-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPrescribedDegree
import Mathlib.Tactic

/-! # Prescribed degree reserve for initial marks -/

public section
open MeasureTheory
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- Sampling constants can be fixed before selecting any finite degree reserve. -/
theorem referencePlanar_canonicalMarks_initialBound_of_prescribedDegree [JetSamplingKernel] :
    ∃ cS c C c₀ : ℝ, 1 ≤ cS ∧ 0 < c ∧ 0 < C ∧ 0 < c₀ ∧
    ∀ a : ℝ≥0∞, a ≠ ⊤ →
    ∃ ε κ γ : ℝ, ∃ B : ℝ≥0∞,
      0 < ε ∧ 4 * a * ENNReal.ofReal ε < 1 ∧ 0 < κ ∧ 0 < γ ∧ B ≠ ⊤ ∧
    ∀ g : ℂ, ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹ < 1 →
    ∃ ht : ∀ f α, (∑' r, (g^(r+1) • referencePlanar_retainedCoefficients
      referencePlanar_canonicalEndpoint f α r).variation Set.univ) ≠ ⊤,
    ∀ (D : InfraredShellData), JetSamplingKernel.Valid D 0 → 2 * infraredScale D 0 ≤ 1 →
    ∀ κ' : ℝ, 0 ≤ κ' → κ' ≤ κ → κ' ≤ c₀ * Real.sqrt (infraredScale D 0) / 4 →
    ∀ κr ρr : ℝ, 0 < κr → κr ≤ c → 0 ≤ ρr →
      2 * κr * Real.sqrt (infraredScale D 0) ≤ 2 * κ' →
    let s := infraredScale D 0
    let A := ENNReal.ofReal ((2 + 48 / (c₀ * Real.sqrt s / 2)^4) * C)
    ENNReal.ofReal (2 * ρr * Real.sqrt s) * A ≤ a →
    ∀ p : Fin 2 → ℝ × ℝ,
    let ν := fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) •
      referencePlanar_retainedCoefficients referencePlanar_canonicalEndpoint f α r) (ht f α)
    let k := shellInverseFourierInterpolation (renormalizedExternalCutoff D 0)
    let V := referencePlanar_initialMark D p k (referencePlanar_endpointMarks ν)
    V.IsIrrelevant ∧ V.normAt κr ρr s ≤
      ENNReal.ofReal (3*cS) * (ENNReal.ofReal (2+48/κr^4) *
        (ENNReal.ofReal (s^(-2 : ℝ)) *
          ((B + 2 * B * (1 - 3 / 4 : ℝ≥0∞)⁻¹) *
            (‖g‖ₑ * (ENNReal.ofReal γ)⁻¹) *
            (1 - ‖g‖ₑ * (ENNReal.ofReal γ)⁻¹)⁻¹ *
            (1 - 4 * a * ENNReal.ofReal ε)⁻¹))) := by
  obtain ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, Hmark⟩ :=
    referencePlanar_initialMark_of_planarTheoremOne
  refine ⟨cS, c, C, c₀, hcS, hc, hC, hc₀, ?_⟩
  intro a ha
  obtain ⟨ε, κ, γ, B, hε, haε, hκ, hγ, hB, H⟩ :=
    referencePlanar_canonicalMarks_of_prescribedDegree a ha
  refine ⟨ε, κ, γ, B, hε, haε, hκ, hγ, hB, ?_⟩
  intro g hg
  obtain ⟨ν, hs, ht, heq, hOne⟩ := H g hg
  refine ⟨ht, ?_⟩
  intro D hD hd κ' hκ' hκ'κ hκc κr ρr hκr hκrc hρr hκs s A hA p ν' k V
  have hb := Hmark D hD hd κ' hκ' hκc κr ρr hκr hκrc hρr hκs p
    (fun f α => referenceUV_sumCoefficients (fun r => g^(r+1) • ν f α r) (hs f α))
    _ (by
      have h := hOne κ' hκ'κ
      exact ⟨h.1, (ENNReal.tsum_le_tsum fun f => mul_le_mul' (pow_le_pow_left' hA f) le_rfl).trans h.2⟩)
  rw [← heq] at hb
  exact hb

end TiltedIsing.Impl.RG
